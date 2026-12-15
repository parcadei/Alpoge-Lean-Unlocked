import P.DerivationEqOnTranscendenceBasis_M23541
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.ArithmeticRepresentations
open Matrix Complex finite_scale_index.L finite_scale_index.fib_100.ProjectivePolynomials Filter
open MvPolynomial (aeval X C)

theorem bounded_generated_family_transfer (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) {ι : Type} [Fintype ι] {c : ι → ℂ} (a : ∀ i, IsIntegral ℚ (c i)) (φ : ℂ →ₗ[ℚ] ℚ) {l : ι → ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, l ⬝ᵥ (σ ∘ c) = 0) : l ⬝ᵥ (fun i => φ (c i)) = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ i, c i ∈ f.rootSet ℂ := ⟨∏ i, minpoly ℚ (c i), fun i =>
    (Polynomial.mem_rootSet_of_ne (Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (a i))).2 (by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval _ _))⟩
  have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
  replace hf := fun i => IntermediateField.subset_adjoin ℚ _ (hf i)
  generalize IntermediateField.adjoin ℚ (f.rootSet ℂ) = K at this hf
  have := Polynomial.IsSplittingField.finiteDimensional K f
  have := Normal.of_isSplittingField (E := K) f
  have : IsGalois ℚ K := {}
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (weighted_projectors_mul_inverse K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  obtain ⟨b, hb⟩ := ((Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)).surjective (φ ∘ₗ K.val.toLinearMap)
  rw [show (fun i => (φ (c i) : ℂ)) = ∑ τ : K ≃ₐ[ℚ] K, (τ b : ℂ) • (s τ ∘ c) from funext fun i => by
    have := congrArg (algebraMap K ℂ) (trace_eq_sum_automorphisms (K := ℚ) (b * ⟨c i, hf i⟩))
    rw [show Algebra.trace ℚ K (b * ⟨c i, hf i⟩) = φ (c i) from LinearMap.congr_fun hb ⟨c i, hf i⟩, map_sum] at this
    rw [Finset.sum_apply]
    exact ((map_ratCast _ _).symm.trans this).trans (Finset.sum_congr rfl fun τ _ => by
      rw [map_mul, map_mul]; exact congrArg _ (hs τ ⟨c i, hf i⟩).symm), dotProduct_sum]
  exact Finset.sum_eq_zero fun τ _ => by rw [dotProduct_smul, h, smul_zero]

abbrev Alg_100 := algebraicClosure ℚ ℂ
abbrev mixed_monomial_coordinate (R : Type) [CommRing R] {n : ℕ} (a : complex_coordinate_condition n ℤ) : complex_coordinate_condition n R := fun i => a i
theorem aeval_eq_zero_of_vanishing {Ω τ : Type} [Finite τ] (𝓛 : Filter Ω) (O : Ω → ValuationSubring ℂ) (pt : Ω → τ → ℂ)
    (h1 : ∀ N : ℕ, 0 < N → ∀ᶠ ω in 𝓛, (O ω).valuation N = 1) (h2 : ∀ ω t, pt ω t ∈ O ω) (g : MvPolynomial τ Alg_100)
    (h : ∀ x : τ → Alg_100, (∀ f : MvPolynomial τ Alg_100, (∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) f) < 1) → aeval x f = 0) →
      aeval x g = 0) : ∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) g) < 1 := by
  have it : ∀ f : MvPolynomial τ Alg_100, ∀ᶠ ω in 𝓛, aeval (pt ω) f ∈ O ω := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨N, is_compatible_lie_extension, k⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 a.2)).exists_integral_multiple
      refine (h1 _ (Int.natAbs_pos.2 is_compatible_lie_extension)).mono fun ω e => ?_
      obtain ⟨b, hb⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O ω) (K := ℂ)).1 k.tower_top
      have v := (O ω).valuation_le_one b
      rw [show (b : ℂ) = _ from hb, zsmul_eq_mul, map_mul, show (O ω).valuation N = 1 by
        rcases Int.natAbs_eq N with q | q <;> rw [q] <;> simp only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg, e],
        one_mul] at v
      rw [MvPolynomial.aeval_C]
      exact ((O ω).valuation_le_one_iff _).1 v
    | add p q a b => exact (a.and b).mono fun ω e => by rw [map_add]; exact add_mem e.1 e.2
    | mul_X p t a => exact a.mono fun ω e => by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem e (h2 ω t)
  let J : Ideal (MvPolynomial τ Alg_100) :=
    { carrier := {f | ∀ᶠ ω in 𝓛, (O ω).valuation (aeval (pt ω) f) < 1}
      add_mem' := fun a b => (Eventually.and a b).mono fun ω e => by
        rw [map_add]; exact Valuation.map_add_lt _ e.1 e.2
      zero_mem' := Eventually.of_forall fun ω => by rw [map_zero, map_zero]; exact zero_lt_one
      smul_mem' := fun c f a => (Eventually.and a (it c)).mono fun ω e => by
        rw [smul_eq_mul, map_mul, map_mul]
        exact (mul_le_of_le_one_left' (((O ω).valuation_le_one_iff _).2 e.2)).trans_lt e.1 }
  have := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨m, hm⟩ := (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Alg_100) J).le h
  exact Eventually.mono hm fun ω e => not_le.1 fun k => e.not_ge (by rw [map_pow, map_pow]; exact one_le_pow₀ k)

variable {D : IsHypersurfacePresentation} {w w' : transform_compatible D.n ℂ}
theorem tendsto_of_flat_valuation_transfer (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (al : ∀ i j, IsIntegral ℚ (w i j)) (e : w * w' = 1) (a : SurjectiveParabolicLieEndomorphism D.L w)
    (f : ∀ b : complex_coordinate_condition D.n ℤ, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) = 0) → w *ᵥ mixed_monomial_coordinate ℂ b = mixed_monomial_coordinate ℂ b)
    (k : ∀ σ : ℂ ≃+* ℂ, is_admissible_complex_matrix D (w.map σ)) : w = 1 := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have s : block_mem_lie_algebra_iff (Pi.single j 1 : complex_coordinate_condition D.n ℝ) = Pi.single j 1 := funext fun k => by
    simp [block_mem_lie_algebra_iff, Pi.single_apply, apply_ite ofReal]
  obtain ⟨c, hc⟩ : ∃ c, c = w *ᵥ Pi.single j 1 - Pi.single j 1 := ⟨_, rfl⟩
  have c1 : ∀ i, c i = (w - 1) i j := fun i => by simp [hc, Pi.single_apply, one_apply]
  have bracket_quadratic_form_le : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (φ ∘ c) = 0 := fun x m => funext fun i => ofReal_injective
    ((congrFun (complex_structure_intertwines_adjoint x _) i).symm.trans (bounded_generated_family_transfer weighted_projectors_mul_inverse (fun i => by
      rw [c1, Matrix.sub_apply, one_apply]
      exact (al i j).sub (by split_ifs; exacts [isIntegral_one, isIntegral_zero])) φ fun σ => by
        have := triv (map_ad_intertwining σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr a))
          ((map_mul σ.mapMatrix w w').symm.trans (by rw [e, map_one])) (k σ) (Pi.single j 1) m
        rw [s, show _ - _ = σ ∘ c from funext fun i => by simp [hc, Pi.single_apply, apply_ite σ]] at this
        exact congrFun this i))
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (φ ∘ c)
  choose b hd using hd
  replace hd : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b = (d : ℚ) • (φ ∘ c) := funext fun i => (hd i).trans (zsmul_eq_mul _ _)
  have evr_100 : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) = 0 := fun x m => by
    rw [hd, show cartier_operator_of_perfect_field (_ • _) = ((d : ℚ) : ℝ) • cartier_operator_of_perfect_field (φ ∘ c) from funext fun i => Rat.cast_mul _ _, mulVec_smul, bracket_quadratic_form_le x m, smul_zero]
  have blm_100 : c ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ mixed_monomial_coordinate ℂ b = 0 := by
    rw [hc, sub_dotProduct, sub_eq_zero, ← vecMul_transpose, ← dotProduct_mulVec]
    refine (congrArg (fun z => _ ⬝ᵥ wᵀ *ᵥ _ *ᵥ z) (f b evr_100).symm).trans ?_
    rw [mulVec_mulVec, mulVec_mulVec, a.scaled_mul_mem_filtration e]
  have def_100 : (φ ∘ c) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b = 0 := by
    rw [← map_zero φ, ← blm_100, dotProduct, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, Function.comp_apply, ← map_smul, Rat.smul_def, mul_comm]
    simp [scaled_mul_mem_filtration, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]
  rw [hd, mulVec_smul, dotProduct_smul, smul_eq_zero_iff_right (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))] at def_100
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  rw [← c1]
  refine Rat.cast_eq_zero.1 (congrFun (by_contra fun z => (quadratic_form_neg frame_residual (w := cartier_operator_of_perfect_field (φ ∘ c)) z).ne ?_) i)
  rw [bracket_quadratic_form_le _ frame_residual, mulVec_zero, smul_zero, add_zero]
  simpa [cartier_operator_of_perfect_field, scaled_mul_mem_filtration, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) def_100

section
variable {n : ℕ}
abbrev FiniteRelationWitnesses (n : ℕ) := Bool × Fin n × Fin n
def differential_lie_comparison_sigma {R : Type} (x : FiniteRelationWitnesses n → R) (b : Bool) : transform_compatible n R := of fun i j => x (b, i, j)
def lie_coordinate_transform (n : ℕ) : Subring ((FiniteRelationWitnesses n → ℂ) → transform_compatible n ℂ) :=
  (Pi.ringHom fun x => (aeval x : MvPolynomial (FiniteRelationWitnesses n) Alg_100 →ₐ[Alg_100] ℂ).toRingHom.mapMatrix).range
theorem lie_comparison_column_mem (b : Bool) : (differential_lie_comparison_sigma · b) ∈ lie_coordinate_transform n := ⟨differential_lie_comparison_sigma X b, funext fun _ => Matrix.ext fun _ _ => MvPolynomial.aeval_X _ _⟩
theorem constant_algebraic_matrix_mem {M : transform_compatible n ℂ} (h : ∀ i j, M i j ∈ Alg_100) : (fun _ => M) ∈ lie_coordinate_transform n :=
  ⟨of fun i j => C ⟨_, h i j⟩, funext fun _ => Matrix.ext fun _ _ => MvPolynomial.aeval_C _ _⟩
theorem transformed_monomial_mem (L : IntegralLieBracket n) {F : (FiniteRelationWitnesses n → ℂ) → transform_compatible n ℂ} (h : F ∈ lie_coordinate_transform n) (a : complex_coordinate_condition n ℤ) :
    (fun x => ad L ℂ (F x *ᵥ mixed_monomial_coordinate ℂ a)) ∈ lie_coordinate_transform n := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨ad L _ (p *ᵥ mixed_monomial_coordinate _ a), funext fun x => (AlgebraicFunctions.map_matrix_ad _ _).trans (congrArg _ (funext fun i =>
    (RingHom.map_mulVec _ p _ i).trans (congrFun (congrArg _ (funext fun j => map_intCast _ _)) i)))⟩
theorem valuation_integral_transform {Ω : Type} (𝓛 : Filter Ω) (O : Ω → ValuationSubring ℂ) (pt : Ω → FiniteRelationWitnesses n → ℂ)
    (h1 : ∀ N : ℕ, 0 < N → ∀ᶠ ω in 𝓛, (O ω).valuation N = 1) (h2 : ∀ ω t, pt ω t ∈ O ω) {G} (g : G ∈ lie_coordinate_transform n)
    (h : ∀ x, (∀ t, IsIntegral ℚ (x t)) → (∀ F ∈ lie_coordinate_transform n, (∀ᶠ ω in 𝓛, ∀ i j, (O ω).valuation (F (pt ω) i j) < 1) → F x = 0) →
      G x = 0) : ∀ᶠ ω in 𝓛, ∀ i j, (O ω).valuation (G (pt ω) i j) < 1 := by
  obtain ⟨g, rfl⟩ := g
  refine eventually_all.2 fun i => eventually_all.2 fun j => aeval_eq_zero_of_vanishing 𝓛 O pt h1 h2 (g i j) fun x hx => ?_
  have e := MvPolynomial.aeval_algebraMap_apply (R := Alg_100) ℂ x
  refine (map_eq_zero (algebraMap Alg_100 ℂ)).1 ((e _).symm.trans (congrFun (congrFun (h _ (fun t => (x t).2) ?_) i) j))
  rintro _ ⟨p, rfl⟩ k
  exact Matrix.ext fun i j => (e (p i j)).trans ((congrArg _ (hx _ (k.mono fun ω c => c i j))).trans (map_zero _))
end
theorem mapped_action_entry_algebraic {y : complex_coordinate_condition D.n ℝ} (al : ∀ i j, IsAlgebraic ℚ (D.exi_101 y i j)) {δ : matrix_transformation_group D.n} (g : real_matrix_condition D.L D.y₀ δ) (σ : ℂ ≃+* ℂ) (i j) :
    (D.exi_101 (arithmeticAction_1 δ y)).map σ i j ∈ Alg_100 := by
  refine IsIntegral.map σ.toRingHom.toRatAlgHom (?_ : D.exi_101 (arithmeticAction_1 δ y) i j ∈ Alg_100)
  rw [hypersurface_evaluation_eq, show block_mem_lie_algebra_iff (arithmeticAction_1 δ y) = exists_congruent_lift_of_small_coordinates ℂ δ *ᵥ block_mem_lie_algebra_iff y from (complexify_mul_vec_1 _ _).trans (congrArg (· *ᵥ _)
    (Matrix.ext fun i j => ofReal_intCast _)), SurjectiveParabolicLieEndomorphism.corrected_block_apply (mul_ad_eq_ad_mul g) (lift_mul_inv_and_inv_mul _).1, algebra_transform_conjugate_1 (lift_mul_inv_and_inv_mul _).2, ← hypersurface_evaluation_eq]
  simp only [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (intCast_mem _ _) (mem_algebraicClosure_iff.2 (al l k)))
    (intCast_mem _ _)
theorem comparison_matrices_inverse {n : ℕ} (O : ValuationSubring ℂ) (w : transform_compatible n ℤ) (h : O.valuation (w.det : ℂ) = 1) : ∃ x : FiniteRelationWitnesses n → ℂ,
    (∀ t, x t ∈ O) ∧ differential_lie_comparison_sigma x true = (Int.castRingHom ℂ).mapMatrix w ∧ differential_lie_comparison_sigma x true * differential_lie_comparison_sigma x false = 1 :=
  ⟨fun t => cond t.1 (w t.2.1 t.2.2) ((w.det : ℂ)⁻¹ * w.adjugate t.2.1 t.2.2), fun ⟨b, i, j⟩ => by
    cases b
    · exact mul_mem ((O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])) (intCast_mem _ _)
    · exact intCast_mem _ _, rfl, by
    show (Int.castRingHom ℂ).mapMatrix w * ((w.det : ℂ)⁻¹ • (Int.castRingHom ℂ).mapMatrix w.adjugate) = 1
    rw [mul_smul_comm, ← map_mul, mul_adjugate, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ, inv_smul_smul₀
      fun z => zero_ne_one ((map_zero _).symm.trans ((congrArg _ z.symm).trans h))]⟩
theorem valuation_comparison_divisibility_consequence {Ω ι : Type} (O : Ω → ValuationSubring ℂ) (P : ι → Ω → Prop) : ∃ 𝓛 : Filter Ω, ∀ A : Ω → Prop, (∀ᶠ ω in 𝓛, A ω) ↔
    ∃ (N : ℕ) (Δ : Finset ι), 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → (∀ δ ∈ Δ, P δ ω) → A ω := by
  classical
  exact ⟨{
    sets := {A | ∃ (N : ℕ) (Δ : Finset ι), 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → (∀ δ ∈ Δ, P δ ω) → ω ∈ A}
    univ_sets := ⟨1, ∅, one_pos, fun _ _ _ => trivial⟩
    sets_of_superset := fun ⟨N, Δ, p, h⟩ s => ⟨N, Δ, p, fun ω a b => s (h ω a b)⟩
    inter_sets := fun ⟨N, Δ, p, h⟩ ⟨N', Δ', p', h'⟩ => ⟨N * N', Δ ∪ Δ', mul_pos p p', fun ω a b => by
      have l : ∀ N : ℕ, (O ω).valuation N ≤ 1 := fun N => ((O ω).valuation_le_one_iff _).2 (natCast_mem _ N)
      rw [Nat.cast_mul, map_mul] at a
      exact ⟨h ω (eq_one_of_one_le_mul_left (l N) (l N') a.ge) fun δ c => b δ (Finset.mem_union_left _ c),
        h' ω (eq_one_of_one_le_mul_right (l N) (l N') a.ge) fun δ c => b δ (Finset.mem_union_right _ c)⟩⟩ },
    fun _ => Iff.rfl⟩

theorem exists_quartic_duplication_matrix (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (lv : F.CanonicalHeights_1) (bs : absolute_value_hypothesis) : arithmetic_polynomial_hypothesis_2 := by
  intro _ _ ch is_term_eval_section finite_of_separating_valuations D y m al
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  have g := fun δ : D.norm_kronecker_eq_mul 3 => (((lv D 3).1 _).1 δ.2).1
  let Ω := {p : ValuationSubring ℂ × transform_compatible D.n ℤ // p.1.valuation (p.2.det : ℂ) = 1 ∧
    (∀ a i j, p.1.valuation ((p.2 * ad D.L ℤ a - ad D.L ℤ (p.2 *ᵥ a) * p.2) i j : ℂ) < 1) ∧
    ∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0) → ∀ i, p.1.valuation ((p.2 *ᵥ a - a) i : ℂ) < 1}
  obtain ⟨𝓛, hL⟩ := valuation_comparison_divisibility_consequence (Ω := Ω) (·.1.1) fun (δ : D.norm_kronecker_eq_mul 3) ω => ∀ (σ : ℂ ≃+* ℂ) i j, ω.1.1.valuation
    (((1 - (D.exi_101 (arithmeticAction_1 δ.1 y)).map σ) * ω.1.2.map (Int.cast : ℤ → ℂ) * (D.exi_101 (arithmeticAction_1 δ.1 y)).map σ : transform_compatible D.n ℂ) i j) < 1
  choose pt p0 p1 p2 using fun ω : Ω => comparison_matrices_inverse ω.1.1 ω.1.2 ω.2.1
  have mv : ∀ (W : transform_compatible D.n ℤ) a, (Int.castRingHom ℂ).mapMatrix W *ᵥ mixed_monomial_coordinate ℂ a = mixed_monomial_coordinate ℂ (W *ᵥ a) := fun W a =>
    funext fun i => ((Int.castRingHom ℂ).map_mulVec W a i).symm
  have az : ∀ a, ad D.L ℂ (mixed_monomial_coordinate ℂ a) = (Int.castRingHom ℂ).mapMatrix (ad D.L ℤ a) := fun a =>
    (AlgebraicFunctions.map_matrix_ad (Int.castRingHom ℂ) a).symm
  have is_integrally_closed_mv_polynomial_fin : ∀ W : transform_compatible D.n ℤ, (fun _ => (Int.castRingHom ℂ).mapMatrix W) ∈ lie_coordinate_transform D.n := fun W =>
    constant_algebraic_matrix_mem fun i j => intCast_mem _ (W i j)
  refine ((hL _).1 (valuation_integral_transform 𝓛 (·.1.1) pt (fun N p => (hL _).2 ⟨N, ∅, p, fun _ a _ => a⟩) p0
    (sub_mem (lie_comparison_column_mem true) (one_mem _)) fun x x1 us => sub_eq_zero.2 (tendsto_of_flat_valuation_transfer weighted_projectors_mul_inverse (w := differential_lie_comparison_sigma x true) (w' := differential_lie_comparison_sigma x false)
      (fun i j => x1 _) (sub_eq_zero.1 (us _ (sub_mem (mul_mem (lie_comparison_column_mem true) (lie_comparison_column_mem false)) (one_mem _))
        (.of_forall fun ω i j => ?_))) (fun z => ?_) (fun a c => funext fun i => ?_) fun σ =>
          polynomial_uniqueness_on_chart ch is_term_eval_section (S := Set.range fun δ : D.norm_kronecker_eq_mul 3 => arithmeticAction_1 δ.1 y) (Set.range_subset_iff.2 fun δ => (g δ).2.le ⟨y, m, rfl⟩)
            (fun P k => (finite_of_separating_valuations D 3 _ θ 𝒯 three_pos dvd_rfl b).1 y m P fun γ c => k _ ⟨⟨γ, c⟩, rfl⟩)
            (Set.forall_mem_range.2 fun δ => ?_)))).imp fun N => Exists.imp fun Δ => And.imp_right
              fun h O w a c1 c2 curve_point_vanishing_of_fiber_hypotheses k i j => ?_
  rotate_right
  · have := h ⟨(O, w), c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ a k i j
    simp only [Pi.sub_apply, Pi.one_apply, p1] at this
    rwa [← map_one (Int.castRingHom ℂ).mapMatrix, ← map_sub] at this
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, p2, sub_self, Matrix.zero_apply, map_zero, zero_lt_one]
  · have mem_subfield_of_algebraic_sequence : ∀ a, differential_lie_comparison_sigma x true * ad D.L ℂ (mixed_monomial_coordinate ℂ a) = ad D.L ℂ (differential_lie_comparison_sigma x true *ᵥ mixed_monomial_coordinate ℂ a) * differential_lie_comparison_sigma x true := fun a => by
      rw [az]
      refine sub_eq_zero.1 (us _ (sub_mem (mul_mem (lie_comparison_column_mem true) (is_integrally_closed_mv_polynomial_fin _)) (mul_mem (transformed_monomial_mem D.L (lie_comparison_column_mem true) a) (lie_comparison_column_mem true)))
        (.of_forall fun ω i j => ?_))
      simp only [Pi.sub_apply, Pi.mul_apply, p1, mv, az]
      rw [← map_mul, ← map_mul, ← map_sub]
      exact ω.2.2.1 a i j
    have s : ∀ i, (Pi.single i 1 : complex_coordinate_condition D.n ℂ) = mixed_monomial_coordinate ℂ (Pi.single i 1) := fun i => funext fun k => by
      simp only [mixed_monomial_coordinate, Pi.single_apply]; split_ifs <;> simp
    rw [pi_eq_sum_univ' z]
    simp only [ad_sum_1, ad_smul_of_comm_ring, mulVec_sum, mulVec_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    simp only [s, mem_subfield_of_algebraic_sequence]
  · refine sub_eq_zero.1 (congrFun (congrFun (us _ (sub_mem (mul_mem (lie_comparison_column_mem true) (is_integrally_closed_mv_polynomial_fin (of fun i _ => a i)))
      (is_integrally_closed_mv_polynomial_fin (of fun i _ => a i))) (.of_forall fun ω i j => ?_)) i) i)
    simp only [Pi.sub_apply, Pi.mul_apply, p1]
    rw [← map_mul, ← map_sub]
    exact ω.2.2.2 a c i
  · have q := constant_algebraic_matrix_mem (mapped_action_entry_algebraic al (g δ) σ.symm)
    have := congrArg σ.mapMatrix (us _ (mul_mem (mul_mem (sub_mem (one_mem _) q) (lie_comparison_column_mem true)) q)
      ((hL _).2 ⟨1, {δ}, one_pos, fun ω _ k i j => by
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, p1]
        exact k δ (Finset.mem_singleton_self δ) σ.symm i j⟩))
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, map_mul, map_sub, map_one, map_zero] at this
    rwa [show σ.mapMatrix ((D.exi_101 (arithmeticAction_1 δ.1 y)).map σ.symm) = D.exi_101 (arithmeticAction_1 δ.1 y) from σ.mapMatrix.apply_symm_apply _] at this

end finite_scale_index.H.ArithmeticRepresentations
