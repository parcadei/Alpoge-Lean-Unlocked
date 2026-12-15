import P.IntegralThetaFamily_M09421
import P.HomogeneousRelationOfDenseMultiples_M66880
import P.Core_M06462

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField MvPolynomial ComplexArithmetic.K is_dependent_over_set

variable {K : Equ_100} {B : Abe_100 K} {ι F : Type} [Field F] {c : AffineRatioCover B.X ι} {R : Subring F}

theorem AffineRatioCover.represents_in_ratio_cover.mem_homogeneous_relation_iff_smul {P : AlgebraicGeometry.Spec (.of F) ⟶ B.X.left} {x y : ι → F}
    (h : c.represents_in_ratio_cover P x) : c.represents_in_ratio_cover P y ↔ ∃ a : Fˣ, y = a • x :=
  SmoothCoordinateFrame.EtaleSolution.smul ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ h

theorem AffineRatioCover.represents_in_ratio_cover.ten_variable_degree_induction {e : Alg_100 →+* ℂ} {P : WittCoordinateLift B (e.comp (algebraMap K Alg_100))} {x : ι → ℂ} {y : ι → Alg_100}
    (h : c.represents_in_ratio_cover P.derivation_compatibility_of_realizations x) (hy : ∀ i, e (y i) = x i) : ∃ Q : TranslatedThresholdFamily B, c.represents_in_ratio_cover Q.derivation_compatibility_of_realizations y := by
  obtain rfl := funext hy
  exact (SmoothCoordinateFrame.EtaleSolution.ten_variable_degree_induction ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (algebraMap K Alg_100) e (P := P.hom) h).imp
    fun _ => And.left

theorem exists_local_fraction_representation [NumberField K] {w : Pad_200 K} (E : TaggedMatrixPreservation w) (z : K) : z ∈ localRing_1 w ↔ ‖E.e z‖ ≤ 1 := by
  have : w = int_106.Int_102.pol_102 (E.e.comp (algebraMap K Alg_100)) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext E.above)
  exact (congrArg (z ∈ localRing_1 ·) this).to_iff.trans (int_106.Int_102.valuation_le_one_iff_norm_le_one_1 _)

private theorem integral_polynomial_evaluation_comparison {p : ℕ} [Fact p.Prime] {ε : Alg_100 →+* PadicAlgCl p} {O : Subring K}
    (mem : ∀ z : K, z ∈ O ↔ ‖ε (algebraMap K Alg_100 z)‖ ≤ 1) {π : O} (hπ : Irreducible π) {y : ι → Alg_100}
    (int : ∀ i, y i ∈ finite_place_subring ε) {Φ Ψ : MvPolynomial ι O} {l : ℕ}
    (zero : aeval y (map O.subtype (Φ ^ l - C π * Ψ)) = 0) :
    ‖ε (eval₂ ((algebraMap K Alg_100).comp O.subtype) y Φ)‖ < 1 := by
  have small : ‖ε (algebraMap K Alg_100 π)‖ < 1 := not_le.1 fun h => hπ.not_isUnit (.of_mul_eq_one ⟨(π : K)⁻¹, by
    rw [mem, map_inv₀, map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h⟩ (Subtype.ext (mul_inv_cancel₀ fun z => hπ.ne_zero (Subtype.ext z))))
  rw [aeval_def, eval₂_map, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, sub_eq_zero] at zero
  refine lt_of_pow_lt_pow_left₀ l zero_le_one ?_
  rw [one_pow, ← norm_pow, ← map_pow, zero, map_mul, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (mem_finite_place_subring_iff.1 ?_)
  rw [eval₂_eq]
  exact sum_mem fun m _ => mul_mem (mem_finite_place_subring_iff.2 ((mem _).1 (Ψ.coeff m).2)) (prod_mem fun i _ => pow_mem (int i) _)

theorem projective_condition_smul_iff {x : ι → F} {a : Fˣ} : projective_polynomial_condition R (a • x) 1 ↔ projective_polynomial_condition R x (a⁻¹ : Fˣ) := by
  simp [projective_polynomial_condition, Units.smul_def, div_eq_mul_inv, mul_comm]

section
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ComplexTorusAction g k Γ} {ψ : ι → V (Fin g) → ℂ} {S : Type} [CommRing S]

private theorem weighted_frame_of_homogeneous_eval {q : ℕ} {F : V (Fin g) → ℂ} (h : period_function_condition_1 X.Ω X.lattice q F) :
    Wei_100 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : auxiliary_index_type (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ NondegenerateAdjointRepresentation (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • exists_kernel_vector_or_bounded_multiplier l = chain_of_injective_reindexing (2 • k • m) := by
    ext <;> simp [chain_of_injective_reindexing, exists_kernel_vector_or_bounded_multiplier, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem period_function_homogeneous_eval {q : ℕ} (h : ∀ l, period_function_condition_1 X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : period_function_condition_1 X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(Wei_100.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => weighted_frame_of_homogeneous_eval (h l)) fun d hd => ?_).integral_of_derivation_valuation_bounds,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (chain_of_injective_reindexing l) a) • (ψ · (a + chain_of_injective_reindexing l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, eval_smul_of_homogeneous_ternary hQ, trdeg_of_independent_coordinate_polynomials, ← zpow_natCast, ← ex_int_mul]
    push_cast
    rw [mul_assoc]

private theorem period_condition_polynomial_eval {q n : ℕ} (h : ∀ i, period_function_condition_1 X.Ω X.lattice q (ψ i)) (f : S →+* ℂ)
    {Φ : MvPolynomial ι S} (hΦ : Φ.IsHomogeneous n) : period_function_condition_1 X.Ω X.lattice (n * q) (fun a => eval₂ f (ψ · a) Φ) ∧
      ∀ z : ℂ, period_function_condition_1 X.Ω X.lattice (n * q) (z • fun a => eval₂ f (ψ · a) Φ) := by
  have form := period_function_homogeneous_eval h (hΦ.map f)
  simp only [eval_map] at form
  exact ⟨form, fun z => (theta_function_space X.Ω X.lattice (n * q)).smul_mem z form⟩

theorem action_compatible_polynomial_eval {σ : Γ} (h : ∀ i, galois_period_compatibility σ.1 (X.action σ) (ψ i) (ψ i)) {f : S →+* ℂ}
    (hf : ∀ s, σ.1 (f s) = f s) (Φ : MvPolynomial ι S) :
    galois_period_compatibility σ.1 (X.action σ) (fun a => eval₂ f (ψ · a) Φ) fun a => eval₂ f (ψ · a) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C s => exact fun a => ⟨1, one_ne_zero, fun _ _ => by simp [hf]⟩
  | add p q hp hq =>
    intro a
    obtain ⟨⟨n, n₀, hn⟩, m, m₀, hm⟩ := And.intro (hp a) (hq a)
    exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' k => by
      simp only [eval₂_add, map_add, hn a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
        hm a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))]⟩
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X, Pi.mul_def] using X.galois_period_compatibility_mul_1 hp (h i)

end

theorem field_property_away_from_prime {r : ℕ} (hr : r.Prime) (scheme : arithmetic_geometry_hypothesis) (regular : arithmetic_geometry_bound_1)
    (iso : arithmetic_geometry_reduction) (h_arg_3811 : geometric_rank_condition r) (retract : geometric_rank_bound r) (basis : arithmetic_geometry_comparison)
    (bounded : geometric_rank_reduction r) (model : arithmetic_geometry_condition_8) : arithmetic_geometric_condition_1 (· ≠ r) := by
  intro K _ A w E ne good
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (Alg_100 →+* ℂ) := ⟨(IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, X, cont, derivation_of_leibniz_1, model⟩ := model K A e
  replace derivation_of_leibniz_1 := derivation_of_leibniz_1 w E r hr ne.symm good
  have nd : ¬ E.p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 d)
  obtain ⟨W, N, Q', Q, q, n, κ, exists_matrix_descent, bal⟩ := retract K e _ k X E.p E.e nd derivation_of_leibniz_1 cont
  obtain ⟨infinite_place_bounds_1, -, -, low⟩ := bounded K e _ k X E.p E.e nd derivation_of_leibniz_1 cont
  obtain ⟨π, hπ⟩ : ∃ π : (localRing_1 w).toSubring, Irreducible π :=
    IsDiscreteValuationRing.exists_irreducible (localRing_1 w)
  have s₀ : 16 * r ^ 2 * q ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr.ne_zero)) exists_matrix_descent.ne_zero
  have even : Even (16 * r ^ 2 * q) := ⟨8 * r ^ 2 * q, by ring⟩
  obtain ⟨⟨m, ψ, b, rat⟩, step⟩ := basis K e _ k X w E r _ π hr.two_le s₀ even hπ derivation_of_leibniz_1 cont
    ⟨infinite_place_bounds_1, fun z => (low 0).2.2.elim fun _ h => h.1 (by simp [z]), fun a => by
      have b₀ : FiniteRelationWitnesses (Fin (dim A)) r := (low 0).2.2.choose
      simpa using (low (a - exists_coordinate_slice_degree_lt_three b₀)).2.1 b₀⟩
  obtain ⟨B, c, u, i, exists_theta_mem_mul_with_smul_identity, co⟩ := model _ m ψ s₀ ⟨r ^ 2 * q, mul_assoc ..⟩ b.form (fun F h => by
    obtain ⟨x, rfl, -⟩ := b.integral_solution_of_inverse_matrices F h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) rat
  refine iso K A B w i (scheme K B w _ c π hπ (regular K B w E e _ c π fun R _ hR => ?_))
  have key := h_arg_3811 _ _ k _ X W N Q' Q q n κ _ R m ψ exists_matrix_descent bal (Subring.map_le_iff_le_comap.2 hR.ge) b
  refine ⟨fun P P' x y hx hy exists_uniform_factorial_threshold gy => ?_, fun Φ Ψ d l hΦ hΨ rel P x hx exists_uniform_factorial_threshold => ?_⟩
  · obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro (exists_theta_mem_mul_with_smul_identity P) (exists_theta_mem_mul_with_smul_identity P')
    obtain ⟨⟨μ, rfl⟩, ν, rfl⟩ := And.intro ((co a).mem_homogeneous_relation_iff_smul.1 hx) ((co a').mem_homogeneous_relation_iff_smul.1 hy)
    obtain ⟨ξ, h⟩ := (key a _ (projective_condition_smul_iff.1 exists_uniform_factorial_threshold)).1 a' _ (projective_condition_smul_iff.1 gy)
    exact ⟨(Units.mk0 ξ h.1)⁻¹ • (ψ · (a - a')), map_sub u a a' ▸ (co _).mem_homogeneous_relation_iff_smul.2 ⟨_, rfl⟩, projective_condition_smul_iff.2 h⟩
  obtain ⟨a, rfl⟩ := exists_theta_mem_mul_with_smul_identity P
  obtain ⟨μ, rfl⟩ := (co a).mem_homogeneous_relation_iff_smul.1 hx
  let f := (e.comp (algebraMap K Alg_100)).comp (localRing_1 w).toSubring.subtype
  have form := period_condition_polynomial_eval b.form f hΦ
  have low : X.IntegralAt_1 r ((finite_place_subring E.e).toSubring.map e) ((f π)⁻¹ • fun a => eval₂ f (ψ · a) Φ) := by
    intro j t ht
    choose y int hy using fun i => b.integral i j t ht
    obtain ⟨P, p⟩ := (co (chain_of_injective_reindexing t)).ten_variable_degree_induction hy
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    have fix : ∀ (σ : Eff_100.bou_100 (e '' K)) s, σ.1 (f s) = f s := fun σ s => σ.2 _ (Set.mem_image_of_mem e s.1.2)
    have val : eval₂ f (ψ · (chain_of_injective_reindexing t)) Φ = e (eval₂ ((algebraMap K Alg_100).comp (localRing_1 w).toSubring.subtype) y Φ) := by
      rw [eval₂_comp_left, show e ∘ y = (ψ · (chain_of_injective_reindexing t)) from funext hy, ← RingHom.comp_assoc]
    have lt := integral_polynomial_evaluation_comparison (O := (localRing_1 w).toSubring) (exists_local_fraction_representation E) hπ int (rel P y p)
    exact step _ (fun a => eval₂ f (ψ · a) Φ) ((even.pow_of_ne_zero two_ne_zero).mul_left d) form.1
      (fun σ => action_compatible_polynomial_eval (rat σ) (fix σ) Φ) j t ht _ val lt
  have := (key a _ (projective_condition_smul_iff.1 exists_uniform_factorial_threshold)).2 d _ (form.2 _) low
  rw [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul, mul_assoc,
    ← div_eq_inv_mul, mul_comm] at this
  rwa [Units.smul_def, eval2_smul_of_is_homogeneous_1 _ hΦ]

end NumberFieldEmbeddings_1
