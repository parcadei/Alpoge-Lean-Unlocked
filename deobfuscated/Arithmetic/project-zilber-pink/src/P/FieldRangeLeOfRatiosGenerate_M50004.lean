import P.ProjectiveGeneratorsTrdegBound_M34195
import P.ExistsResidueSpecialization_M35742
import P.SiegelZilberPinkHeightBound_M91952

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound Subring

theorem exists_automorphism_extending_algebraic_numbers (τ : Alg_100 →+* ℂ) : ∃ σ : ℂ ≃+* ℂ, ∀ c : Alg_100, σ c = τ c :=
  (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 Alg_100.toSubfield ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h)).1 τ
theorem exists_ring_hom_extension_of_integral_injective {S R k : Type} [CommRing S] [CommRing R] [Field k] [IsAlgClosed k] {φ : S →+* R} (i : φ.IsIntegral)
    (j : Function.Injective φ) (ε : S →+* k) : ∃ ε' : R →+* k, ε'.comp φ = ε := by
  algebraize [φ]
  haveI := RingHom.ker_isPrime ε
  obtain ⟨q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := R) (RingHom.ker ε) ⊥
    ((RingHom.injective_iff_ker_eq_bot φ).1 j ▸ bot_le :)
  haveI : q.LiesOver (RingHom.ker ε) := ⟨e.symm⟩
  letI := ε.kerLift.toAlgebra
  haveI : FaithfulSMul (S ⧸ RingHom.ker ε) k := (faithfulSMul_iff_algebraMap_injective _ _).2 ε.kerLift_injective
  haveI : Module.IsTorsionFree (S ⧸ RingHom.ker ε) (R ⧸ q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let ψ : (R ⧸ q) →ₐ[S ⧸ RingHom.ker ε] k := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun a => ψ.commutes (Ideal.Quotient.mk _ a)⟩
section
variable {F : Type} [Field F] [CharZero F] {S : Subring F} {a : F}
def eventually_bounded_family_relation_of_mem_adjoin (S : Subring F) : Subring F where
  carrier := {a | ∃ n : ℕ, n ≠ 0 ∧ n * a ∈ S}
  mul_mem' := fun ⟨n, n0, u⟩ ⟨k, com_109, w⟩ => ⟨n * k, mul_ne_zero n0 com_109, by convert mul_mem u w using 1; push_cast; ring⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨n, n0, u⟩ ⟨k, com_109, w⟩ => ⟨n * k, mul_ne_zero n0 com_109, by
    convert add_mem (mul_mem (natCast_mem S k) u) (mul_mem (natCast_mem S n) w) using 1; push_cast; ring⟩
  zero_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨n, n0, u⟩ => ⟨n, n0, by simpa using u⟩
theorem le_eventual_adjoin : S ≤ eventually_bounded_family_relation_of_mem_adjoin S := fun a u => ⟨1, one_ne_zero, by simpa using u⟩
theorem local_valuation_specialization : letI := (inclusion (le_eventual_adjoin (S := S))).toAlgebra; IsLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) (eventually_bounded_family_relation_of_mem_adjoin S) := by
  letI := (inclusion (le_eventual_adjoin (S := S))).toAlgebra
  refine ⟨?_, fun ⟨a, n, n0, u⟩ => ⟨⟨⟨_, u⟩, _, n, mem_nonZeroDivisors_of_ne_zero n0, rfl⟩, Subtype.ext (mul_comm _ _)⟩,
    fun e => ⟨1, congrArg _ (inclusion_injective _ e)⟩⟩
  rintro ⟨_, n, m, rfl⟩
  have : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (nonZeroDivisors.ne_zero m)
  exact .of_mul_eq_one ⟨(n : F)⁻¹, n, nonZeroDivisors.ne_zero m, by simp [this]⟩ (Subtype.ext (mul_inv_cancel₀ this))
theorem exists_integral_nat_multiple (i : IsIntegral (eventually_bounded_family_relation_of_mem_adjoin S) a) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral S (n * a) := by
  letI := (inclusion (le_eventual_adjoin (S := S))).toAlgebra
  haveI := local_valuation_specialization (S := S)
  haveI : IsScalarTower S (eventually_bounded_family_relation_of_mem_adjoin S) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, n, m, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization ((nonZeroDivisors ℕ).map (Nat.castRingHom S)) a
  exact ⟨n, nonZeroDivisors.ne_zero m, u⟩
theorem exists_extension_to_adjoined_constants {k : Type} [Field k] [CharZero k] (ε : S →+* k) : ∃ ε' : eventually_bounded_family_relation_of_mem_adjoin S →+* k, ε'.comp (inclusion le_eventual_adjoin) = ε := by
  letI := (inclusion (le_eventual_adjoin (S := S))).toAlgebra
  haveI := local_valuation_specialization (S := S)
  exact ⟨_, IsLocalization.lift_comp (M := (nonZeroDivisors ℕ).map (Nat.castRingHom S)) (by
    rintro ⟨_, n, m, rfl⟩; simpa using nonZeroDivisors.ne_zero m)⟩
end
theorem top_valuation_eq_one {a : ℂ} (n : a ≠ 0) : (⊤ : ValuationSubring ℂ).valuation a = 1 :=
  ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨a, trivial⟩).1 (.of_mul_eq_one ⟨a⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ n)))
section
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {σ τ : ℂ ≃+* ℂ} {y y' y'' : complex_coordinate_condition D.n ℝ} {u u' : ℕ → transform_compatible D.n ℤ} {M : ℕ} {K : BoundedLieFiltration}
theorem exists_inverse_conjugate_lattice (h : C.GaloisLevelCompatibility σ y y' u) : ∃ w, C.GaloisLevelCompatibility σ.symm y' y w ∧ ∀ N, 0 < N → ConjugatePeriodLattice N (w N * u N) 1 ∧ ConjugatePeriodLattice N (u N * w N) 1 := by
  obtain ⟨w, a, b⟩ := C.inv _ _ _ _ h
  obtain ⟨w', -, c⟩ := C.inv _ _ _ _ a
  refine ⟨w, a, fun N n => ⟨b N n, conjugate_period_lattice_trans (congruent_mul_left (conjugate_period_lattice_trans (B := w' N * w N * u N) ?_ ?_) conjugate_period_lattice_refl) (c N n)⟩⟩
  · simpa using congruent_mul_left (is_symm_congr (c N n)) (conjugate_period_lattice_refl (A := u N))
  · simpa [mul_assoc] using congruent_mul_left (conjugate_period_lattice_refl (A := w' N)) (b N n)
theorem exists_arithmetic_action_between_lifts (h : C.GaloisLevelCompatibility σ y y' u) (h' : C.GaloisLevelCompatibility σ y y'' u') (m : 0 < M) (e : ConjugatePeriodLattice M (u M) (u' M)) : ∃ γ ∈ D.norm_kronecker_eq_mul M, y'' = arithmeticAction_1 γ y' := by
  obtain ⟨γ, k, a, b⟩ := exists_action_and_conjugate_lattices h h'
  obtain ⟨w, -, c⟩ := exists_inverse_conjugate_lattice h
  refine ⟨γ, mem_congruence_image_iff.2 ⟨(mem_congruence_image_iff.1 k).1, conjugate_period_lattice_trans ?_ (conjugate_period_lattice_trans (congruent_mul_left (is_symm_congr (conjugate_period_lattice_trans e (b M m))) conjugate_period_lattice_refl) (c M m).2)⟩, a⟩
  simpa [mul_assoc] using congruent_mul_left (conjugate_period_lattice_refl (A := γ.1)) (is_symm_congr (c M m).2)
theorem CompatibleLevelCorrespondences.at (h : CompatibleLevelCorrespondences C σ M) (l : ThresholdIndexedPath M) (m : y ∈ D.X) : ∃ y' u, C.GaloisLevelCompatibility σ y y' u ∧ ConjugatePeriodLattice M (u M) 1 :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨y', w, c, d⟩ := exists_compatible_conjugate_point a l.1 l.2 m; ⟨y', w, c, conjugate_period_lattice_trans d b⟩
theorem galois_level_refl (m : y ∈ D.X) : C.GaloisLevelCompatibility (.refl ℂ) y y fun _ => 1 := by simpa [one_matrix_action] using galois_compatibility_refl (C := C) (one_mem _) m
theorem CompatibleLevelCorrespondences.exists_root_reflection_matrix : CompatibleLevelCorrespondences C (.refl ℂ) M := ⟨_, _, _, galois_level_refl (mem_connectedComponentIn D.mem), conjugate_period_lattice_refl⟩
theorem CompatibleLevelCorrespondences.symm (h : CompatibleLevelCorrespondences C σ M) (l : ThresholdIndexedPath M) : CompatibleLevelCorrespondences C σ.symm M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨w, c, d⟩ := exists_inverse_conjugate_lattice a
  ⟨_, _, w, c, conjugate_period_lattice_trans (by simpa using congruent_mul_left (conjugate_period_lattice_refl (A := w M)) (is_symm_congr b)) (d M l.1).1⟩
theorem CompatibleLevelCorrespondences.trans (h : CompatibleLevelCorrespondences C σ M) (h' : CompatibleLevelCorrespondences C τ M) (l : ThresholdIndexedPath M) : CompatibleLevelCorrespondences C (σ.trans τ) M :=
  let ⟨_, _, _, a, b⟩ := h; let ⟨_, _, c, d⟩ := h'.at l (C.wf _ _ _ _ a).2.1
  ⟨_, _, _, C.mul _ _ _ _ _ _ _ a c, by simpa using congruent_mul_left d b⟩
theorem CompatibleLevelCorrespondences.galois_prime_set_estimate (h : CompatibleLevelCorrespondences C σ M) (m : 0 < M) {M' : ℕ} (l : M' ∣ M) : CompatibleLevelCorrespondences C σ M' :=
  let ⟨_, _, _, a, b⟩ := h; ⟨_, _, _, a, conjugate_period_lattice_trans (level_reduction_eq_of_congruence a m l) (conjugate_period_lattice_of_dvd_1 l b)⟩
theorem bou_100.symm (h : bou_100 K σ) : bou_100 K σ.symm := fun a m => σ.symm_apply_eq.2 (h a m).symm
theorem bou_100.trans (h : bou_100 K σ) (h' : bou_100 K τ) : bou_100 K (σ.trans τ) := fun a m => (congrArg τ (h a m)).trans (h' a m)
theorem fixed_of_padic_approximation [FiniteDimensional ℚ K] (h : ∀ a : 𝓞 K, σ (a : K) = (a : K)) : bou_100 K σ := fun a m => by
  haveI : NumberField K := ⟨⟩
  obtain ⟨b, c, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (⟨a, m⟩ : K)
  rw [show a = (b : K) / (c : K) from (congrArg Subtype.val e).symm, map_div₀, h, h]
variable {V : ValuationSubring ℂ}
theorem DirectSumDecomposition.symm (h : DirectSumDecomposition V σ) : DirectSumDecomposition V σ.symm := fun x a => by
  simpa using (h _ (a.algHom σ.symm.toRingHom.toRatAlgHom)).symm
theorem DirectSumDecomposition.trans (h : DirectSumDecomposition V σ) (h' : DirectSumDecomposition V τ) : DirectSumDecomposition V (σ.trans τ) := fun x a => (h' _ (a.algHom σ.toRingHom.toRatAlgHom)).trans (h x a)
end

namespace LocalEvaluationField
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {y y' : complex_coordinate_condition D.n ℝ} {a a' a'' : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' : ℕ} {i : Fin (C.r 3)} {j : Fin W.n} {σ τ : ℂ ≃+* ℂ} {u : ℕ → transform_compatible D.n ℤ} {u₀ : transform_compatible D.n ℤ} {Ψ : W.F ≃+* W.F}
  {V : ValuationSubring ℂ}
theorem specialization_span_le_adjoin : W.action_mem_iff (S ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤) ≤ eventually_bounded_family_relation_of_mem_adjoin (W.action_mem_iff S) := fun a h => by
  have : S ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤ ≤ W.action_mem_iff (eventually_bounded_family_relation_of_mem_adjoin S) := sup_le (le_eventual_adjoin.trans le_valuation_closure) (weighted_sum_bound_1 fun c _ =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict (eventually_bounded_family_relation_of_mem_adjoin S) fun q =>
      ⟨q.den, q.den_ne_zero, (congrArg (· ∈ S) (by rw [← map_natCast (Rat.castHom W.F), ← map_mul, q.den_mul_eq_num, map_intCast])).mpr
        (intCast_mem S q.num)⟩) _ (Subsingleton.elim _ _))
  exact exists_integral_nat_multiple (closure_mono_of_le this h)
theorem exists_complex_extension_to_join (ε : S →+* ℂ) : ∃ ε' : W.action_mem_iff (S ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤) →+* ℂ, ε'.comp (inclusion (le_sup_left.trans le_valuation_closure)) = ε := by
  obtain ⟨ε₁, rfl⟩ := exists_ring_hom_extension_of_integral_injective (φ := inclusion (le_valuation_closure (S := S))) (fun a => integralClosure.isIntegral a) (inclusion_injective _) ε
  obtain ⟨ε₂, rfl⟩ := exists_extension_to_adjoined_constants ε₁
  exact ⟨ε₂.comp (inclusion specialization_span_le_adjoin), rfl⟩
theorem algebra_le_adjoined_constants : W.B ⊤ M i ≤ eventually_bounded_family_relation_of_mem_adjoin (W.B O M i) := fun _ h =>
  let ⟨n, a, b⟩ := specialization_span_le_adjoin (S := W.Z O i) (valuation_space_mono (generated_space_le_of_mem le_sup_right fun l => le_sup_left (a := W.Z O i) (coordinate_mem_chart l)) h.2)
  ⟨n, a, mul_mem (natCast_mem _ n) h.1, b⟩
theorem adjoined_constants_le_join (l : S ≤ S' ⊔ algebraic_relation_of_cofinite_specializations W.F O) : eventually_bounded_family_relation_of_mem_adjoin S ≤ S' ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤ := fun a ⟨n, n0, h⟩ => by
  simpa [n0] using mul_mem (le_sup_right (a := S') (derivation_variable_mem_supported (O := ⊤) (c := (n : Alg_100)⁻¹) trivial)) (sup_le_sup_left (specialization_mono_1 le_top) _ (l h))
theorem AdmissibleSubobjectAction.c (h : W.AdmissibleSubobjectAction σ u Ψ) (c : Alg_100) : Ψ (algebraMap _ _ c) = algebraMap _ _ (sq_le_sum_norm_pow_sq σ c) := h.cs c _ rfl
theorem AdmissibleSubobjectAction.c' (h : W.AdmissibleSubobjectAction σ u Ψ) (c : Alg_100) : Ψ.symm (algebraMap _ _ c) = algebraMap _ _ (sq_le_sum_norm_pow_sq σ.symm c) :=
  Ψ.symm_apply_eq.2 (h.cs _ c (σ.apply_symm_apply _).symm).symm
theorem AdmissibleSubobjectAction.action_mem_iff (h : W.AdmissibleSubobjectAction σ u Ψ) (d : DirectSumDecomposition V σ) : Ψ a ∈ W.action_mem_iff (W.Z V.toSubring i) ↔ a ∈ W.action_mem_iff (W.Z V.toSubring i) := by
  have k : ∀ (σ : ℂ ≃+* ℂ) (Ψ : W.F ≃+* W.F), DirectSumDecomposition V σ → (∀ c, Ψ (algebraMap _ _ c) = algebraMap _ _ (sq_le_sum_norm_pow_sq σ c)) →
      (∀ l, Ψ (W.f i l) = W.f i l) → ∀ a ∈ W.action_mem_iff (W.Z V.toSubring i), Ψ a ∈ W.action_mem_iff (W.Z V.toSubring i) := fun σ Ψ d c f a =>
    map_mem_closure_1 Ψ.toRingHom fun s m => le_valuation_closure (generated_space_le_of_mem (S := (W.Z V.toSubring i).comap Ψ.toRingHom) (weighted_sum_bound_1 fun x u =>
      (congrArg (· ∈ W.Z V.toSubring i) (c x)).mpr (le_sup_left (a := algebraic_relation_of_cofinite_specializations _ _) (derivation_variable_mem_supported ((d _ (mem_algebraicClosure_iff.1 x.2)).2 u))))
      (fun l => (congrArg (· ∈ W.Z V.toSubring i) (f l)).mpr (coordinate_mem_chart l)) m)
  exact ⟨fun m => Ψ.symm_apply_apply a ▸ k _ _ d.symm h.c' (fun l => Ψ.symm_apply_eq.2 (h.fx i l).symm) _ m, k _ _ d h.c (h.fx i) a⟩
theorem AdmissibleSubobjectAction.B (h : W.AdmissibleSubobjectAction σ u Ψ) (d : DirectSumDecomposition V σ) (l : ThresholdIndexedPath M) : Ψ a ∈ W.B V.toSubring M i ↔ a ∈ W.B V.toSubring M i :=
  and_congr (h.lv M l a).1 (h.action_mem_iff d)
theorem RationalAndLocalMatrixData.symplectic_similitude_restriction {u₁ : transform_compatible D.n ℤ} (h : W.RationalAndLocalMatrixData σ M u₀ a a') (e : ConjugatePeriodLattice M u₁ u₀) : W.RationalAndLocalMatrixData σ M u₁ a a' := fun y y' w z m c => h y y' w z m (conjugate_period_lattice_trans c e)
theorem RationalAndLocalMatrixData.galois_prime_set_estimate (h : W.RationalAndLocalMatrixData σ M u₀ a a') (m : 0 < M') (l : M ∣ M') : W.RationalAndLocalMatrixData σ M' u₀ a a' := fun y y' w z k c =>
  h y y' w z k (conjugate_period_lattice_trans (level_reduction_eq_of_congruence k m l) (conjugate_period_lattice_of_dvd_1 l c))
theorem GoodReductionPrime.exists_base_coordinates_of_galois_stable_line {N p : ℕ} {v : PadicComplexValuation p} (P : W.GoodReductionPrime N v) [FiniteDimensional ℚ K] (d : DirectSumDecomposition v.V σ) : bou_100 K σ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
  have k : ∀ n : ℕ, ∀ a ∈ K, a ∈ v.V → ∃ w : v.V, σ a - a = p ^ n * w := fun n => by
    induction n with
    | zero => exact fun a m u => ⟨⟨_, sub_mem ((d a ((Algebra.IsAlgebraic.isAlgebraic (⟨a, m⟩ : K)).algHom K.val)).2 u) u⟩, by simp⟩
    | succ n ih =>
      intro a m u
      obtain ⟨z, e⟩ := P.pr.2.2.2 a m u
      refine (ih _ (div_mem (sub_mem m (intCast_mem K z)) (natCast_mem K p)) e).imp fun w hw => ?_
      rw [pow_succ', mul_assoc, ← hw, map_div₀, map_sub, map_intCast, map_natCast]; field_simp; ring
  have e : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m u => by
    obtain ⟨w, hw⟩ := k 0 a m u
    have := P.pr.2.2.1.toIsHausdorff.haus w fun n => by
      obtain ⟨x, hx⟩ := k n a m u
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨x, Subtype.ext (by simpa using hw.symm.trans hx)⟩
    simpa [this, sub_eq_zero] using hw
  exact fun a m => (v.V.mem_or_inv_mem a).elim (e a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (e _ (inv_mem m) u))
theorem GoodReductionPrime.exists_fixed_tripotent_of_idempotent {N p : ℕ} {v : PadicComplexValuation p} (P : W.GoodReductionPrime N v) : v.V.valuation N = 1 := by
  obtain ⟨a, b, e⟩ := ((P.pr.1.coprime_iff_not_dvd.2 fun d => P.pr.2.1 (d.mul_left 3)).cast : IsCoprime (p : v.V) N)
  refine (v.V.valuation_eq_one_iff N).1 (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u => ?_))
  exact v.lt.ne ((v.V.valuation_eq_one_iff p).1 (isUnit_of_mul_isUnit_right u))

variable {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} (A : W.LocalArithmeticCompatibility H N)
include A
namespace LocalArithmeticCompatibility
theorem admissible_action_fixes_level_elements (h : W.AdmissibleSubobjectAction σ u Ψ) (k : bou_100 K σ) (m : a ∈ W.S j) : Ψ a = a := by
  have c : ∀ b, Ψ (W.κ b) = W.κ b := fun b => let ⟨c, e, _, w⟩ := A.exists_integral_lift_of_integer b; w ▸ h.cs c c (e ▸ k _ (b : K).2).symm
  refine (A.generated_subring_le_iff (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨c, h.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ ?_)⟩ m
  exact eval_mem_of_sup_inf_closed (S := Ψ.toRingHom.eqLocus (.id _)) c (h.fx _) _
theorem exists_cone_evaluation_witness (k : bou_100 K σ) : CompatibleLevelCorrespondences C σ 3 :=
  ⟨_, (C.ex 3 σ three_pos dvd_rfl (k _ A.fin.2.1)).1 _ (mem_connectedComponentIn D.mem)⟩
theorem bounded_parameter_set_of_profile (l : W.S j ≤ S) (h : W.absolute_value_profile_condition S σ) : bou_100 K σ :=
  haveI := A.fin.1; fixed_of_padic_approximation fun a => let ⟨c, e, _, w⟩ := A.exists_integral_lift_of_integer a; e ▸ h c (w ▸ l (A.residue_mem_subring a))
theorem local_matrix_data_algebra_map (c : Alg_100) : W.RationalAndLocalMatrixData σ M u₀ (algebraMap _ _ c) (algebraMap _ _ (sq_le_sum_norm_pow_sq σ c)) := fun _ _ _ _ m _ e =>
  (A.eval_rational_period_map e.1 c).lift_unique_of_jacobian e ▸ A.eval_rational_period_map (C.wf _ _ _ _ m).2.1 _
theorem level_monodromy_comparison (l : 0 < M) (m : a' ∈ W.Ari_100 M)
    (h : ∀ y z, W.IntegralMatrixHypotheses y a z → ∃ y' u, C.GaloisLevelCompatibility σ y y' u ∧ ConjugatePeriodLattice M (u M) u₀ ∧ W.IntegralMatrixHypotheses y' a' (σ z)) : W.RationalAndLocalMatrixData σ M u₀ a a' := fun y _ _ z k c e => by
  obtain ⟨_, _, k', c', e'⟩ := h y z e
  obtain ⟨γ, g, rfl⟩ := exists_arithmetic_action_between_lifts k' k l (conjugate_period_lattice_trans c' (is_symm_congr c))
  exact A.integral_hypotheses_action g m e'
theorem local_matrix_data_refl (l : 0 < M) (m : a ∈ W.Ari_100 M) : W.RationalAndLocalMatrixData (.refl ℂ) M 1 a a := A.level_monodromy_comparison l m fun _ _ e => ⟨_, _, galois_level_refl e.1, conjugate_period_lattice_refl, e⟩
theorem local_matrix_data_unique (k : bou_100 K σ) (m : C.GaloisLevelCompatibility σ y y' u) (l : 0 < M) (h : W.RationalAndLocalMatrixData σ M (u M) a a') (h' : W.RationalAndLocalMatrixData σ M (u M) a a'') : a' = a'' := by
  classical
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  obtain ⟨L, q, e⟩ := A.field_tower_polynomial_criterion (Ψ.symm (a' - a''))
  obtain ⟨x, r, t⟩ := A.den {a, Ψ.symm (a' - a'')}
  obtain ⟨z, e1, -⟩ := t a (by simp)
  obtain ⟨z', e2, spe_100⟩ := t (Ψ.symm (a' - a'')) (by simp)
  obtain ⟨x', w, n, g⟩ := exists_compatible_conjugate_point m (mul_pos l q.1) (q.2.mul_left M) r
  have cg : ∀ Q, Q ∣ M * L → ConjugatePeriodLattice Q (w Q) (u Q) := fun Q d =>
    conjugate_period_lattice_trans (level_reduction_eq_of_congruence n (mul_pos l q.1) d) (conjugate_period_lattice_trans (conjugate_period_lattice_of_dvd_1 d g) (is_symm_congr (level_reduction_eq_of_congruence m (mul_pos l q.1) d)))
  have := (c.lv L q _).2 e x x' w z' n (cg _ (dvd_mul_left _ _)) e2
  rw [Ψ.apply_symm_apply] at this
  have := this.lift_unique_of_jacobian ((h x x' w z n (cg _ (dvd_mul_right _ _)) e1).fg_adjoin_and_is_transcendence_basis (h' x x' w z n (cg _ (dvd_mul_right _ _)) e1))
  exact sub_eq_zero.1 ((map_eq_zero Ψ.symm).1 (spe_100 (by simpa using this)))
theorem exists_admissible_action_iff_matrix_data (k : bou_100 K σ) (l : ThresholdIndexedPath M) (m : CompatibleLevelCorrespondences C σ M) : ∃ u Ψ, W.AdmissibleSubobjectAction σ u Ψ ∧ ∀ a ∈ W.Ari_100 M, ∀ a', W.RationalAndLocalMatrixData σ M 1 a a' ↔ Ψ a = a' := by
  obtain ⟨_, _, u, m, g⟩ := m
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k m
  exact ⟨u, Ψ, c, fun a e a' => ⟨fun h => A.local_matrix_data_unique k m l.1 ((c.lv M l a).2 e) (h.symplectic_similitude_restriction g), fun h => h ▸ ((c.lv M l a).2 e).symplectic_similitude_restriction (is_symm_congr g)⟩⟩
theorem exists_subring_iff_local_matrix_data (k : bou_100 K σ) (l : ThresholdIndexedPath M) : ∃ T : Subring W.F, ∀ a ∈ W.Ari_100 M, a ∈ T ↔ W.RationalAndLocalMatrixData σ M 1 a a := by
  by_cases m : CompatibleLevelCorrespondences C σ M
  · obtain ⟨_, Ψ, -, h⟩ := A.exists_admissible_action_iff_matrix_data k l m
    exact ⟨Ψ.toRingHom.eqLocus (.id _), fun a e => (h a e a).symm⟩
  · exact ⟨⊤, fun a _ => ⟨fun _ y y' u _ q c => (m ⟨y, y', u, q, c⟩).elim, fun _ => trivial⟩⟩
theorem local_matrix_data_refl_1 (k : bou_100 K σ) (l : ThresholdIndexedPath M) (m : a ∈ W.S j) : W.RationalAndLocalMatrixData σ M u₀ a a := fun y y' u z q _ e => by
  obtain ⟨Ψ, c⟩ := A.act σ _ _ _ k q
  exact A.admissible_action_fixes_level_elements c k m ▸ (c.lv M l a).2 (A.le_arithmetic_family_of_three_dvd l.2 m) y y' u z q conjugate_period_lattice_refl e
theorem local_matrix_data_trans (l : ThresholdIndexedPath M) (m : CompatibleLevelCorrespondences C σ M) (m' : CompatibleLevelCorrespondences C τ M) (e : a'' ∈ W.Ari_100 M) (h : W.RationalAndLocalMatrixData σ M 1 a a') (h' : W.RationalAndLocalMatrixData τ M 1 a' a'') :
    W.RationalAndLocalMatrixData (σ.trans τ) M 1 a a'' := A.level_monodromy_comparison l.1 e fun y z q =>
  let ⟨_, _, b, c⟩ := m.at l q.1; let ⟨_, _, b', c'⟩ := m'.at l (C.wf _ _ _ _ b).2.1
  ⟨_, _, C.mul _ _ _ _ _ _ _ b b', by simpa using congruent_mul_left c' c, h' _ _ _ _ b' c' (h _ _ _ _ b c q)⟩
theorem rational_and_local_matrix_data_symm (k : bou_100 K σ) (l : ThresholdIndexedPath M) (m : CompatibleLevelCorrespondences C σ M) (e : a' ∈ W.Ari_100 M) (h : W.RationalAndLocalMatrixData σ M 1 a a') : W.RationalAndLocalMatrixData σ.symm M 1 a' a := by
  obtain ⟨_, Ψ, c, w⟩ := A.exists_admissible_action_iff_matrix_data k.symm l (m.symm l)
  have := A.local_matrix_data_trans l m (m.symm l) ((c.lv M l _).1.2 e) h ((w _ e _).2 rfl)
  rw [RingEquiv.self_trans_symm] at this
  exact (w _ e _).2 (A.ext fun y z q => this _ _ _ _ (galois_level_refl q.1) conjugate_period_lattice_refl q).symm
theorem generation_bounds_of_le_sup (n : V.valuation N = 1) (l : ThresholdIndexedPath M) (h : W.S j ≤ S) (h' : S ≤ W.S j ⊔ W.B V.toSubring M (W.i j)) :
    W.NumberFieldGenerationBounds V.toSubring M (W.i j) S := by
  refine ⟨l, h'.trans (sup_le (A.le_arithmetic_family_of_three_dvd l.2) inf_le_left), _, A.le_arithmetic_family_of_three_dvd l.2 (A.single_mem_weight_space_1 j), (A.gen j).2.1,
    le_valuation_closure (le_sup_left (a := S) (h (A.generated_subring_le_iff.1 le_rfl).2.2)), fun a m => ?_⟩
  obtain ⟨n, u⟩ := (sup_le ((le_sup_left.trans (A.valuation_ring_eq_localization V n).le).trans fun _ ⟨n, u⟩ => ⟨n, le_valuation_closure u⟩) (inf_le_right.trans (le_extension_of_mem _)) :
    W.S j ⊔ W.B V.toSubring M (W.i j) ≤ localize_at_element _ _ (le_valuation_closure (A.identity_coefficient_mem_coordinate_ring V))) (h' m)
  exact ⟨n, by rw [pow_succ', mul_assoc]; exact mul_mem (le_valuation_closure (A.identity_coefficient_mem_coordinate_ring V)) u⟩
theorem valuation_eval_eq_one (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l ∈ T, IsUnit (⟨_, A.indexed_value_mem l⟩ : W.S j) := by
  obtain ⟨T, m, q⟩ := A.exists_set_of_variable_factors j
  refine ⟨T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  refine .of_mul_eq_one (⟨_, eval_mem_of_sup_inf_closed A.residue_mem_subring A.indexed_value_mem P⟩ * ⟨_, (A.generated_subring_le_iff.1 le_rfl).2.2⟩) (Subtype.ext ?_)
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [LocalEvaluationField.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
theorem derivation_tower_empty_tail (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.NumberFieldGenerationBounds O M (W.i j) S) : ∃ (σ : ℂ ≃+* ℂ) (y : _), W.WittCoordinateLift y (σ.symm.toRingHom.comp ε) := by
  obtain ⟨lv, sl, h, hl, h0, hi, k⟩ := o
  obtain ⟨ε, rfl⟩ := exists_complex_extension_to_join ε
  have b : W.B ⊤ M (W.i j) ≤ W.action_mem_iff (S ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤) := inf_le_right.trans (valuation_space_mono (A.algebraic_relation_of_specializations.trans (sup_le_sup_right l _)))
  obtain ⟨σ, e⟩ := exists_automorphism_extending_algebraic_numbers (ε.comp ((algebraMap Alg_100 W.F).codRestrict _ fun c => le_valuation_closure (le_sup_right (a := S) (derivation_variable_mem_supported trivial))))
  obtain ⟨T, m, q⟩ := A.valuation_eval_eq_one j
  obtain ⟨y, u⟩ := A.homogeneous_system_of_integral_extension M _ (σ.symm.toRingHom.comp (ε.comp (inclusion b))) lv (fun a c w => σ.symm_apply_eq.2
    ((congrArg ε (Subtype.ext w)).trans (e c).symm)) (A.ne_zero_of_order_eq_one j) ⟨T, m, fun r t a w => (congrArg (fun x => σ.symm (ε x)) (Subtype.ext w)).trans_ne
      ((q r t).map (σ.symm.toRingHom.comp (ε.comp (inclusion (l.trans (le_sup_left.trans le_valuation_closure)))))).ne_zero⟩
  have hb : h ∈ W.B ⊤ M (W.i j) := let ⟨n, w⟩ := k 1 (one_mem _)
    ⟨hl, valuation_space_mono (coordinate_ring_mono le_top) (IsIntegral.of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w))⟩
  have n : σ.symm (ε ⟨h, b hb⟩) ≠ 0 := ((IsUnit.of_mul_eq_one ⟨h⁻¹, valuation_space_mono (sup_le_sup_left (specialization_mono_1 le_top) _) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map (σ.symm.toRingHom.comp ε)).ne_zero
  refine ⟨σ, y, fun a => ?_⟩
  obtain ⟨r, w⟩ := k a a.2
  convert A.hol_100 (u ⟨_, mul_mem (pow_mem hl _) (sl a.2), valuation_space_mono (coordinate_ring_mono le_top) w⟩) ((u ⟨h, hb⟩).pow (r + 1)) (pow_ne_zero _ n) using 1
  · simp [h0]
  · refine eq_div_of_mul_eq (pow_ne_zero _ n) ?_
    rw [mul_comm, ← map_pow]
    exact (map_mul (σ.symm.toRingHom.comp ε) _ _).symm
theorem countable_field_growth_estimate (ε : S →+* ℂ) (l : W.S j ≤ S) (o : W.NumberFieldGenerationBounds O M (W.i j) S) (h : ∀ (σ : ℂ ≃+* ℂ) y, W.WittCoordinateLift y (σ.symm.toRingHom.comp ε) →
    CompatibleLevelCorrespondences C σ M ∧ ∀ a ∈ S, W.RationalAndLocalMatrixData σ M 1 a a) : ∃ y, W.WittCoordinateLift y ε := by
  obtain ⟨σ, y, u⟩ := A.derivation_tower_empty_tail ε l o
  obtain ⟨y', w, m, c⟩ := (h σ y u).1.at o.1 u.pow_mul_mem_of_span_mul_le
  exact ⟨y', fun a => σ.apply_symm_apply (ε a) ▸ (h σ y u).2 a a.2 y y' w _ m c (u a)⟩
theorem exists_extension_preserving_coordinate_lifts {ε : S →+* ℂ} (h : W.WittCoordinateLift y ε) : ∃ ε' : ↥(S ⊔ algebraic_relation_of_cofinite_specializations W.F O) →+* ℂ, ∀ y', W.WittCoordinateLift y' ε → W.WittCoordinateLift y' ε' := by
  have k := specialize_of_kernel_inclusion h.pow_mul_mem_of_span_mul_le (sup_le h.le (weighted_sum_bound_1 (O := O) fun c _ => (A.eval_rational_period_map h.pow_mul_mem_of_span_mul_le c).pow_mul_mem_of_span_mul_le))
  refine ⟨_, fun y' h' => .ana_100 (((k.exists_residue_specialization _).lift_unique_of_jacobian h).symm ▸ h') fun ⟨_, c, m, rfl⟩ => ?_⟩
  exact (A.eval_rational_period_map h.pow_mul_mem_of_span_mul_le c).lift_unique_of_jacobian (k.exists_residue_specialization le_sup_right ⟨_, c, m, rfl⟩) ▸ A.eval_rational_period_map h'.pow_mul_mem_of_span_mul_le c
theorem orbit_relation_iff_exists_action {ε : S →+* ℂ} (lv : ThresholdIndexedPath M) (l : S ≤ W.Ari_100 M) (f : W.B O M (W.i j) ≤ S ⊔ algebraic_relation_of_cofinite_specializations W.F O) (h : W.WittCoordinateLift y ε) :
    W.WittCoordinateLift y' ε ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = finite_scale_index.arithmeticAction_1 γ y := by
  obtain ⟨ε', k⟩ := A.exists_extension_preserving_coordinate_lifts (O := ⊤) h
  exact ⟨fun h' => A.sep M _ _ y y' lv (A.ne_zero_of_order_eq_one j) ((k y h).exists_residue_specialization (algebra_le_adjoined_constants.trans (adjoined_constants_le_join f))) ((k y' h').exists_residue_specialization _),
    fun ⟨γ, m, e⟩ a => e ▸ A.integral_hypotheses_action m (l a.2) (h a)⟩
end LocalArithmeticCompatibility
end LocalEvaluationField

theorem field_range_le_of_ratios_generate : ThetaDivisionTower := fun D C s K W l H N A j => by
  haveI := A.fin.1
  refine ⟨fun O M S ε => A.derivation_tower_empty_tail ε, fun ε => ⟨⟨fun ⟨y, h⟩ b a e => (h b).lift_unique_of_jacobian (e ▸ A.eventually_scale_pow_mul_le h.pow_mul_mem_of_span_mul_le a), fun h => A.countable_field_growth_estimate ε le_rfl
    (A.generation_bounds_of_le_sup (top_valuation_eq_one (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) exists_ne_zero_and_nat_for_all_valuations le_rfl le_sup_left) fun σ y u => ?_⟩, fun y y' =>
      A.orbit_relation_iff_exists_action exists_ne_zero_and_nat_for_all_valuations (A.le_arithmetic_family_of_three_dvd dvd_rfl) ((A.isi_100 _).trans A.algebraic_relation_of_specializations)⟩, fun V M S ε r => ⟨fun h => A.countable_field_growth_estimate ε r.le r.exists_finite_valuation_neighborhood fun σ y u => ?_,
    fun y y' => A.orbit_relation_iff_exists_action r.exists_finite_valuation_neighborhood.1 r.exists_finite_valuation_neighborhood.2.1 r.full⟩⟩
  · have k : bou_100 K σ := fixed_of_padic_approximation fun a => (σ.symm_apply_eq.1 ((u ⟨_, A.residue_mem_subring a⟩).lift_unique_of_jacobian (A.eventually_scale_pow_mul_le u.pow_mul_mem_of_span_mul_le a))).symm.trans (h _ a rfl)
    exact ⟨A.exists_cone_evaluation_witness k, fun a => A.local_matrix_data_refl_1 k exists_ne_zero_and_nat_for_all_valuations⟩
  · have k : W.absolute_value_profile_condition S σ := fun c m => (σ.symm_apply_eq.1 ((u ⟨_, m⟩).lift_unique_of_jacobian (A.eval_rational_period_map u.pow_mul_mem_of_span_mul_le c))).symm.trans (h _ c rfl)
    exact ⟨(r.germ_rigidity_of_local_constancy σ).1 k, (r.germ_rigidity_of_local_constancy σ).2 (.inl k)⟩

end finite_scale_index.extended_lie_algebra
