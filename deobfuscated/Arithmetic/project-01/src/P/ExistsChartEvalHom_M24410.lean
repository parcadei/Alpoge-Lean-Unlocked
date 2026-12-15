import P.MemLocalRingOfMemChart_M79517
import P.AevalSmulOfIsHomogeneous_M51295

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

theorem exists_chart_eval_hom (Y : ProjectiveImageCriterion k K) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ φ : Y.exists_chart_for_parameter_fiber b →ₐ[k] ℂ, ∀ (P : MvPolynomial (Fin (Y.M + 1)) k) (w : Y.exists_chart_for_parameter_fiber b),
      (w : K) = aeval (fun i => Y.x i / Y.x b) P → φ w = aeval (fun i => y i / y b) P := by
  let π : MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.exists_chart_for_parameter_fiber b :=
    aeval fun i => ⟨Y.x i / Y.x b, div_coordinate_mem_chart_1 Y b i⟩
  have h_loc_7243 : ∀ p, ((π p : Y.exists_chart_for_parameter_fiber b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro p
    change (Y.exists_chart_for_parameter_fiber b).val (π p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : Function.Surjective π := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((h_loc_7243 p).trans hp)⟩
  set z : Fin (Y.M + 1) → ℂ := fun i => y i / y b with hz
  have hzy : z = (y b)⁻¹ • y := by
    funext i
    simp [z, div_eq_inv_mul]
  have hle : RingHom.ker π ≤ RingHom.ker (aeval (R := k) z) := by
    have h1 : RingHom.ker π = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← h_loc_7243]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, PrimeFieldPolynomial.ker_aeval_normalized _ _ (Y.x_ne b), Ideal.span_le]
    rintro G hG
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hG with rfl | ⟨⟨e, hG⟩, hx0⟩
    · simp [z, div_self hb]
    · rw [hzy, PrimeFieldPolynomial.aeval_smul_of_is_homogeneous hG, hy G e hG hx0, mul_zero]
  let χ : Y.exists_chart_for_parameter_fiber b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  have hχ : ∀ p, χ (π p) = aeval z p := by
    intro p
    have : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p) = Ideal.Quotient.mk _ p := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change Ideal.Quotient.liftₐ _ (aeval z) hle
      ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p)) = _
    rw [this]
    rfl
  refine ⟨χ, fun P w hw => ?_⟩
  have : w = π P := Subtype.ext (hw.trans (h_loc_7243 P).symm)
  rw [this, hχ]

theorem chart_hom_apply (Y : ProjectiveImageCriterion k K) {y : Fin (Y.M + 1) → ℂ} {b : Fin (Y.M + 1)}
    (hb : y b ≠ 0) {φ : Y.exists_chart_for_parameter_fiber b →ₐ[k] ℂ}
    (hφ : ∀ (P : MvPolynomial (Fin (Y.M + 1)) k) (w : Y.exists_chart_for_parameter_fiber b),
      (w : K) = aeval (fun i => Y.x i / Y.x b) P → φ w = aeval (fun i => y i / y b) P)
    {F : MvPolynomial (Fin (Y.M + 1)) k} {e : ℕ} (hF : F.IsHomogeneous e) (w : Y.exists_chart_for_parameter_fiber b)
    (hw : (w : K) = aeval Y.x F / Y.x b ^ e) : aeval y F = y b ^ e * φ w := by
  have height_ratio_le : ∀ {L : Type} [Field L] [Algebra k L] (v : Fin (Y.M + 1) → L),
      aeval (fun i => v i / v b) F = (v b)⁻¹ ^ e * aeval v F := by
    intro L _ _ v
    have : (fun i => v i / v b) = (v b)⁻¹ • v := by
      funext i
      simp [div_eq_inv_mul]
    rw [this, PrimeFieldPolynomial.aeval_smul_of_is_homogeneous hF]
  have hw' : (w : K) = aeval (fun i => Y.x i / Y.x b) F := by
    rw [hw, height_ratio_le, inv_pow, div_eq_inv_mul]
  rw [hφ F w hw', height_ratio_le, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]

theorem exists_local_ring_extension (Y : ProjectiveImageCriterion k K) {b : Fin (Y.M + 1)} (φ : Y.exists_chart_for_parameter_fiber b →ₐ[k] ℂ)
    (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)) (hq : RingHom.ker φ ≤ q.asIdeal) :
    ∃ ψ : chart_prime_subring Y b q →+* ℂ, ∀ w : Y.exists_chart_for_parameter_fiber b,
      ψ ⟨w, mem_local_ring_of_mem_chart Y b q w.2⟩ = φ w := by
  classical
  have eva_108 : ∀ s : Y.exists_chart_for_parameter_fiber b, s ∉ q.asIdeal → φ s ≠ 0 := fun s hs h0 =>
    hs (hq ((RingHom.mem_ker).2 h0))
  have key : ∀ (v : K) (s s' a a' : Y.exists_chart_for_parameter_fiber b), s ∉ q.asIdeal → s' ∉ q.asIdeal →
      (s : K) * v = a → (s' : K) * v = a' → φ a / φ s = φ a' / φ s' := by
    intro v s s' a a' hs hs' ha ha'
    have h : a * s' = a' * s := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, ← ha, ← ha']
      ring
    rw [div_eq_div_iff (eva_108 s hs) (eva_108 s' hs'), ← map_mul, ← map_mul, h]
  have hmem : ∀ v : chart_prime_subring Y b q, ∃ s : Y.exists_chart_for_parameter_fiber b, s ∉ q.asIdeal ∧ (s : K) * v ∈ Y.exists_chart_for_parameter_fiber b :=
    fun v => v.2
  choose s hs ha using hmem
  have com_102 : ∀ (v : chart_prime_subring Y b q) (t c : Y.exists_chart_for_parameter_fiber b), t ∉ q.asIdeal → (t : K) * v = c →
      φ ⟨_, ha v⟩ / φ (s v) = φ c / φ t := fun v t c ht hc =>
    key v (s v) t ⟨_, ha v⟩ c (hs v) ht rfl hc
  have h1 : (1 : Y.exists_chart_for_parameter_fiber b) ∉ q.asIdeal := q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top
  refine ⟨{ toFun := fun v => φ ⟨_, ha v⟩ / φ (s v)
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_ }, ?_⟩
  · rw [com_102 1 1 1 h1 (by simp), map_one, div_one]
  · intro v u
    have finite_family_of_valuation_bound : s v * s u ∉ q.asIdeal := fun h =>
      (q.isPrime.mem_or_mem h).elim (hs v) (hs u)
    rw [com_102 (v * u) (s v * s u) (⟨_, ha v⟩ * ⟨_, ha u⟩) finite_family_of_valuation_bound (by
      simp only [Subalgebra.coe_mul, Subring.coe_mul]; ring)]
    rw [map_mul, map_mul, mul_div_mul_comm]
  · rw [com_102 0 1 0 h1 (by simp), map_zero, zero_div]
  · intro v u
    have finite_family_of_valuation_bound : s v * s u ∉ q.asIdeal := fun h =>
      (q.isPrime.mem_or_mem h).elim (hs v) (hs u)
    rw [com_102 (v + u) (s v * s u) (s u * ⟨_, ha v⟩ + s v * ⟨_, ha u⟩) finite_family_of_valuation_bound (by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subring.coe_add]; ring)]
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (eva_108 _ (hs v)) (eva_108 _ (hs u))]
    ring
  · intro w
    change φ ⟨_, ha _⟩ / φ (s _) = φ w
    rw [com_102 _ 1 w h1 (by simp), map_one, div_one]

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
