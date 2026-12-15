import P.PowerBasisDifferentBound_M63508
import P.MatrixBoundsOfEntrywiseApprox_M70457
import P.AdMulResidueEqZero_M41786
import P.SymplecticSimilitudeProductTransport_M51153

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralExtensions.M
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.Z.Ari_100 Filter Topology
open MvPolynomial (eval X aeval aeval_X pderiv)
open NormedSpace (exp)
open Complex (ofReal)
variable {n : ℕ} {D : IsHypersurfacePresentation} {Q : MvPolynomial (Fin D.n) ℚ}

lemma polynomial_intertwine_of_linear {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] (f : A →+* B) (x : σ → A) (Q : MvPolynomial σ ℚ) :
    f (aeval x Q) = aeval (f ∘ x) Q := MvPolynomial.comp_aeval_apply x f.toRatAlgHom Q
lemma eval_hom_map_mul_vec {F A : Type} [CommRing F] [CommRing A] (f : F →+* A) (g : transform_compatible n F) (x : complex_coordinate_condition n A) :
    MvPolynomial.eval₂Hom f x ∘ (g.map MvPolynomial.C *ᵥ X) = g.map f *ᵥ x := funext fun i => by simp [mulVec, dotProduct]
lemma preserves_hypersurface_of_eval_invariant {F : Type} [Field F] [CharZero F] {g : transform_compatible D.n F} (h : ∀ Q, PositiveTraceInvolution D Q → ∀ x, aeval (g *ᵥ x) Q = aeval x Q) : preserves_hypersurface D g := by
  intro Q i A _ _ f x
  have k : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (f : F →+* A) (x : complex_coordinate_condition D.n A), MvPolynomial.eval₂Hom f x
      (aeval (g.map MvPolynomial.C *ᵥ X) Q - aeval X Q) = aeval (g.map f *ᵥ x) Q - aeval x Q := fun f x => by
    rw [map_sub, polynomial_intertwine_of_linear, polynomial_intertwine_of_linear, eval_hom_map_mul_vec]
    exact congrArg (_ - aeval · Q) (funext (MvPolynomial.eval₂Hom_X' f x))
  rw [← sub_eq_zero, ← k, MvPolynomial.funext (q := 0) fun x => (k (RingHom.id F) x).trans (sub_eq_zero.2 (h Q i x)), map_zero]
lemma preserves_hypersurface_of_aeval {F : Type} [Field F] [CharZero F] {g : transform_compatible D.n F} (j : F →+* ℂ) (h : ∀ Q, PositiveTraceInvolution D Q → ∀ x, aeval (g.map j *ᵥ x) Q = aeval x Q) :
    preserves_hypersurface D g := preserves_hypersurface_of_eval_invariant fun Q i x => j.injective (by rw [polynomial_intertwine_of_linear, polynomial_intertwine_of_linear, map_matrix_mul_vec_1]; exact h Q i _)
lemma real_bound_of_theta_relations {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (i : Fin n) : f ∘ Pi.single i 1 = Pi.single i 1 :=
  funext fun k => by simp [Pi.single_apply, apply_ite f]
lemma map_ad_intertwining {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {g : transform_compatible D.n R} (h : SurjectiveParabolicLieEndomorphism D.L g) : SurjectiveParabolicLieEndomorphism D.L (g.map f) := fun x => by
  have k : ∀ i, g.map f * ad D.L R' (Pi.single i 1) = ad D.L R' (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rwa [map_mul, map_mul, map_matrix_ad, map_matrix_ad, map_matrix_mul_vec_1, real_bound_of_theta_relations] at this
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_sum_1, ad_smul_of_comm_ring, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, k]
lemma has_deriv_at_aeval_1 {σ : Type} [Fintype σ] {u : ℂ → σ → ℂ} {u' : σ → ℂ} {t : ℂ} (h : ∀ o, HasDerivAt (u · o) (u' o) t)
    (Q : MvPolynomial σ ℚ) : HasDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u t) (pderiv o Q) * u' o) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t (a : ℂ)
  | add P Q a b => simpa [add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    rw [add_comm, mul_comm _ (u t i)]
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_assoc, apply_ite (aeval (u t))]
lemma has_deriv_at_linear_map_exp_smul {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℂ] ℂ) (t : ℂ) :
    HasDerivAt (fun t : ℂ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)
variable (D) in
def BoundedLieFiltration (φ : complex_coordinate_condition D.n ℂ → ℂ) : Prop := ∀ x v, φ (exp (ad D.L ℂ x) *ᵥ v) = φ v
open scoped Matrix.Norms.Operator in
lemma exists_integral_curve_on_compact (h : PositiveTraceInvolution D Q) : BoundedLieFiltration D (aeval · Q) := fun x v => by
  have k : ∀ v, ∑ i, aeval v (pderiv i Q) * (ad D.L ℂ x *ᵥ v) i = 0 := fun v => by
    have k : ∀ j, ∑ i, aeval v (pderiv i Q) * (ad D.L ℂ (Pi.single j 1) *ᵥ v) i = 0 := fun j => by
      have := congrArg (aeval v) (h (Pi.single j 1))
      rw [← real_bound_of_theta_relations (algebraMap ℚ ℂ), ← map_matrix_ad]
      simpa [mulVec, dotProduct] using this
    rw [pi_eq_sum_univ' x]
    simp only [ad_sum_1, ad_smul_of_comm_ring, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ (x _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, k, mul_zero, Finset.sum_const_zero]
  have d1 : ∀ (t : ℂ) i, HasDerivAt (fun t : ℂ => (exp (t • ad D.L ℂ x) *ᵥ v) i) (((ad D.L ℂ x * exp (t • ad D.L ℂ x)) *ᵥ v) i) t :=
    fun t i => has_deriv_at_linear_map_exp_smul (ad D.L ℂ x) (LinearMap.proj i ∘ₗ (mulVecBilin ℂ ℂ).flip v) t
  simp only [← mulVec_mulVec] at d1
  have d : ∀ t : ℂ, HasDerivAt (fun t : ℂ => aeval (exp (t • ad D.L ℂ x) *ᵥ v) Q) 0 t := fun t =>
    (has_deriv_at_aeval_1 (u := fun t => exp (t • ad D.L ℂ x) *ᵥ v) (d1 t) Q).congr_deriv (k _)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
lemma BoundedLieFiltration.comp {φ} (h : BoundedLieFiltration D φ) {g : transform_compatible D.n ℂ} (u : IsUnit g) (a : SurjectiveParabolicLieEndomorphism D.L g) : BoundedLieFiltration D fun v => φ (g *ᵥ v) := fun x v => by
  have d := (isUnit_iff_isUnit_det g).1 u
  have := h (g *ᵥ x) (g *ᵥ v)
  rwa [a.adjoint_matrix_eq (mul_nonsing_inv g d), Matrix.exp_conj _ _ u, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ d, ← mulVec_mulVec] at this
lemma BoundedLieFiltration.chain_of_injective_reindexing {φ} (h : BoundedLieFiltration D φ) (x : complex_coordinate_condition D.n ℝ) (v) : φ ((exp (ad D.L ℝ x)).map ofReal *ᵥ v) = φ v := by rw [N.AnalyticContinuity_9.map_of_real_matrix_exp, ← ad_complexification, h]
lemma exists_positive_recurrence_sequence {k k' : transform_compatible n ℝ} (e : k * k' = 1) {B : ℝ} (b : ∀ i r s, |(k ^ i) r s| ≤ B ∧ |(k' ^ i) r s| ≤ B) {O : Set (transform_compatible n ℝ)}
    (o : O ∈ 𝓝 1) : ∃ m, 0 < m ∧ k ^ m ∈ O := by
  have c := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -B) (b := B)
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun i => (fun r s => (k ^ i) r s, fun r s => (k' ^ i) r s)) fun i =>
    ⟨fun r _ s _ => abs_le.1 (b i r s).1, fun r _ s _ => abs_le.1 (b i r s).2⟩
  have t1 : Tendsto (fun i => k ^ φ i) atTop (𝓝 (of a.1)) := t.fst_nhds
  have t2 : Tendsto (fun i => k' ^ φ i) atTop (𝓝 (of a.2)) := t.snd_nhds
  have q : ∀ i, k ^ i * k' ^ i = 1 := fun i => pow_mul_pow_eq_one i e
  rw [tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t1.mul t2) (.of_forall fun i => (q _).symm)] at o
  obtain ⟨i, h⟩ := (((t1.comp (tendsto_add_atTop_nat 1)).mul t2).eventually o).exists
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (m i.lt_succ_self)
  refine ⟨d + 1, d.succ_pos, Set.mem_of_eq_of_mem ?_ h⟩
  rw [Function.comp_apply, show φ (i + 1) = d + 1 + φ i from hd.trans (by omega), pow_add k (d + 1), mul_assoc, q, mul_one]
lemma eve_101 {g : transform_compatible D.n ℝ} (r : analytic_on_complex_ball.differential_height_family_condition D g) : ∃ m, 0 < m ∧ ∀ φ, BoundedLieFiltration D φ → ∀ v, φ (g.map ofReal ^ m *ᵥ v) = φ v := by
  obtain ⟨Y, -, e, -⟩ := polynomial_differentiation_condition_1.A.exists_polynomial_inverse_family analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (r.2 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  obtain ⟨k, rk, com_109, rfl⟩ : ∃ k, analytic_on_complex_ball.differential_height_family_condition D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ g = exp (ad D.L ℝ Y) * k :=
    ⟨_, Z.PolynomialDifferentials_2.finite_family_condition_mul (exp_ad_preserves_locus D (-Y)) r, by
      rw [← mulVec_mulVec, e, mulVec_mulVec, ad_neg_2, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec], by
      rw [← mul_assoc, ad_neg_2, exp_mul_exp_neg, one_mul]⟩
  have p : ∀ i, N.ProductFieldAutomorphism D (k ^ i) ∧ k ^ i *ᵥ D.y₀ = D.y₀ := fun i => by
    induction i with
    | zero => exact ⟨N.AnalyticDerivatives.identity_product_field_automorphism, one_mulVec _⟩
    | succ i h => exact ⟨pow_succ k i ▸ N.AnalyticDerivatives.matrix_condition_mul_1 h.1 rk.1, by rw [pow_succ, ← mulVec_mulVec, com_109, h.2]⟩
  obtain ⟨B, b⟩ := analytic_on_complex_ball.P.large_degree_power_bounds (D := D)
  obtain ⟨m, m0, h⟩ := exists_positive_recurrence_sequence (mul_nonsing_inv k rk.1.1) (fun i r s => by
    have := b _ (p i).1 r s
    rwa [(p i).2, ← inv_pow'] at this) (polynomial_differentiation_condition_1.A.mab_100 univ_mem)
  obtain ⟨x, -, h⟩ := h (p m).1
  have a := Z.PolynomialDifferentials_2.product_automorphism_of_real_1 rk.1
  have q : ∀ i φ, BoundedLieFiltration D φ → ∀ v, φ ((exp (ad D.L ℝ Y) * k).map ofReal ^ i *ᵥ v) = φ ((k ^ i).map ofReal *ᵥ v) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro φ f v
      rw [pow_succ', pow_succ', Z.PolynomialDifferentials_2.real_matrix_cast_mul k, ← mulVec_mulVec, ← mulVec_mulVec, ← ih _ (f.comp ((isUnit_iff_isUnit_det _).2 a.1) a.2)]
      generalize (exp (ad D.L ℝ Y) * k).map ofReal ^ i *ᵥ v = w
      rw [Z.PolynomialDifferentials_2.real_matrix_cast_mul, ← mulVec_mulVec, f.chain_of_injective_reindexing]
  exact ⟨m, m0, fun φ f v => by rw [q m φ f, ← h, f.chain_of_injective_reindexing]⟩
lemma eq_zero_of_three_pow_dvd_smul {σ : Type} (d : ℕ) (w : MvPolynomial σ ℤ) (h : ¬ 3 ∣ d) (k : ∀ i, ∃ b, d ^ i • w = 3 ^ i • b) : w = 0 := by
  ext m
  obtain ⟨b, e⟩ := k (w.coeff m).natAbs
  replace e := (MvPolynomial.coeff_smul m _ w).symm.trans ((congrArg (·.coeff m) e).trans (MvPolynomial.coeff_smul m _ b))
  rw [nsmul_eq_mul, nsmul_eq_mul] at e
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((Nat.isCoprime_iff_coprime.2 ((Nat.prime_three.coprime_iff_not_dvd.2 h).pow _
    _)).dvd_of_dvd_mul_left ⟨_, e⟩) (by rw [Int.natAbs_natCast]; exact Nat.lt_pow_self (by norm_num))
lemma invariant_subspace_isometry {Λ : Type} [AddCommGroup Λ] (s : ∀ (d : ℕ) (w : Λ), ¬ 3 ∣ d → (∀ i, ∃ b, d ^ i • w = 3 ^ i • b) → w = 0)
    (t : ∀ w : Λ, 3 • w = 0 → w = 0) (P : Λ) (m : ℕ) :
    0 < m → ∀ N T : AddMonoid.End Λ, T = 1 + 3 • N → (T ^ m) P = P → 3 • N P = 0 := by
  have key : ∀ (d : ℕ) (S : AddMonoid.End Λ) w, ¬ 3 ∣ d → (d : AddMonoid.End Λ) w + 3 • S w = 0 → w = 0 := fun d S w h e =>
    s d w h fun i => ⟨((-S) ^ i) w, by
      rw [AddMonoid.End.natCast_apply] at e
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', mul_smul, ih, smul_comm, ← map_nsmul _ d, eq_neg_of_add_eq_zero_left e, ← smul_neg, map_nsmul, ← mul_smul]
        rfl⟩
  induction m using Nat.strong_induction_on with | _ m ih =>
  rintro m0 N _ rfl h
  by_cases c : 3 ∣ m
  · obtain ⟨e, rfl⟩ := c
    rw [pow_mul] at h
    exact key 1 (N + N * N) _ (by norm_num) (t _ (ih e (by omega) (by omega) (((1 : ℕ) + 3 • (N + N * N)) * 3 • N) _
      (by rw [Nat.cast_one]; noncomm_ring) h))
  obtain ⟨S, e⟩ : ∃ S, (1 + 3 • N) ^ m = 1 + (m + 3 • S) * 3 • N := by
    clear ih m0 h c
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih => exact ih.elim fun S e => ⟨S + N * (m + 3 • S), by rw [pow_succ', e, Nat.cast_succ]; noncomm_ring⟩
  rw [e] at h
  exact key m S _ c (add_eq_left.1 h)
lemma exists_common_denominator {σ : Type} (Q : MvPolynomial σ ℚ) : ∃ (d : ℕ) (P : MvPolynomial σ ℤ), d ≠ 0 ∧ ∀ v : σ → ℂ, aeval v P = d * aeval v Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, .C a.num, a.den_ne_zero, fun v => by simp [Rat.cast_def, mul_div_cancel₀]⟩
  | add P Q a b =>
    obtain ⟨⟨d, P, d0, a⟩, e, Q, e0, b⟩ := a, b
    exact ⟨d * e, e * P + d * Q, mul_ne_zero d0 e0, fun v => by simp only [map_add, map_mul, map_natCast, a, b, Nat.cast_mul]; ring⟩
  | mul_X P i a =>
    obtain ⟨d, P, d0, a⟩ := a
    exact ⟨d, P * X i, d0, fun v => by simp only [map_mul, aeval_X, a, mul_assoc]⟩
lemma integral_action_preserves_hypersurface {γ : matrix_transformation_group D.n} (g : γ ∈ D.norm_kronecker_eq_mul 3) : preserves_hypersurface D (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1) := preserves_hypersurface_of_aeval (Rat.castHom ℂ) fun Q i v => by
  obtain ⟨m, m0, h⟩ := eve_101 (Z.PolynomialDifferentials_2.lift_satisfies_family_condition (((canonical_heights D 3).1 γ).1 g).1)
  obtain ⟨d, P, d0, e⟩ := exists_common_denominator Q
  choose G hG using exists_entry_sub_one_eq_mul g
  let T := aeval (R := ℤ) (γ.1.map MvPolynomial.C *ᵥ X : complex_coordinate_condition D.n (MvPolynomial (Fin D.n) ℤ))
  have t : ∀ P, ∃ P', T P = P + 3 • P' := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp⟩
    | add P Q a b => obtain ⟨⟨P', a⟩, Q', b⟩ := a, b; exact ⟨P' + Q', by rw [map_add, a, b, smul_add]; abel⟩
    | mul_X P i a =>
      obtain ⟨P', a⟩ := a
      have : T (X i) = X i + 3 * ∑ j, .C (G i j) * X j := by
        simp only [T, aeval_X, mulVec, dotProduct, map_apply, fun j => sub_eq_iff_eq_add'.1 (hG i j)]
        simp [add_mul, Finset.sum_add_distrib, one_apply, Finset.mul_sum, mul_assoc]
      exact ⟨P' * T (X i) + P * ∑ j, .C (G i j) * X j, by rw [map_mul, a, add_mul, smul_mul_assoc, smul_add, this]; ring⟩
  choose N hN using t
  let N' : AddMonoid.End (MvPolynomial (Fin D.n) ℤ) := AddMonoidHom.mk' N fun a b => smul_right_injective _ three_ne_zero
    (add_left_cancel (a := a + b) ((hN _).symm.trans (by simp only [map_add, hN a, hN b, smul_add]; abel)))
  obtain ⟨T', hT⟩ : ∃ T' : AddMonoid.End (MvPolynomial (Fin D.n) ℤ), ∀ P, T' P = T P := ⟨T.toRingHom.toAddMonoidHom, fun _ => rfl⟩
  have k : ∀ v P, aeval v (T P) = aeval (exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ v) P := fun v P =>
    (MvPolynomial.comp_aeval_apply _ (aeval v) P).trans (congrArg (aeval · P) (eval_hom_map_mul_vec (algebraMap ℤ ℂ) _ v))
  have k' : ∀ (i : ℕ) v, aeval v ((T' ^ i) P) = aeval (exists_congruent_lift_of_small_coordinates ℂ γ ^ i *ᵥ v) P := fun i => by
    induction i with
    | zero => simp
    | succ i ih => exact fun v => by rw [pow_succ', pow_succ, ← mulVec_mulVec, ← ih, ← k, ← hT]; rfl
  have z : 3 • N P = 0 := invariant_subspace_isometry eq_zero_of_three_pow_dvd_smul (fun w h => (smul_eq_zero.1 h).resolve_left three_ne_zero) P m m0 N' T'
    (AddMonoidHom.ext fun P => (hT P).trans (hN P)) (MvPolynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
      (MvPolynomial.funext fun v => by
        rw [MvPolynomial.eval_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def, k', e, e,
          ← show (exists_congruent_lift_of_small_coordinates ℝ γ).map ofReal = exists_congruent_lift_of_small_coordinates ℂ γ from Matrix.ext fun _ _ => Complex.ofReal_intCast _]
        exact congrArg _ (h _ (exists_integral_curve_on_compact i) v)))
  have := k v P
  rw [hN, z, add_zero, e, e] at this
  rw [show (integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1).map (Rat.castHom ℂ) = exists_congruent_lift_of_small_coordinates ℂ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0) this).symm
lemma derivation_frame_base_change {T : Submodule ℝ (complex_coordinate_condition D.n ℝ)} {c : complex_coordinate_condition D.n ℝ} (m : c ∈ D.X) (t : c ∈ T) (h : ∀ y, y ∈ T ↔ ∀ x ∈ T, ad D.L ℝ x *ᵥ y = 0) :
    ∃ a ∈ T, ∀ v, ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ v = 0 → v ∈ T := by
  have cm : ∀ a ∈ T, ∀ b ∈ T, Commute (ad D.L ℝ a) (ad D.L ℝ b) := fun a p b q => sub_eq_zero.1 (by rw [← ad_mul_vec_eq_commutator, (h b).1 q a p, ad_zero_2])
  obtain ⟨a, p, exi_136⟩ := (measure fun a => Module.finrank ℝ (LinearMap.ker (ad D.L ℝ a).mulVecLin)).wf.has_min T ⟨c, t⟩
  have sk : ∀ v, ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ v = 0 → ad D.L ℝ a *ᵥ v = 0 := fun v z => by_contra fun o =>
    ((fiber_matrix_pos_def (mem_homogeneous_system_1 m)).dotProduct_mulVec_pos o).ne' (by
      rw [star_trivial, finite_type_of_open_fiber_point, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, ad_skew_adjoint, mulVec_mulVec _ (ad D.L ℝ a), affine_map_intertwines,
        ((Commute.one_right _).add_right (((cm a p c t).pow_right 2).smul_right _)).eq, ← mulVec_mulVec, z]
      simp)
  refine ⟨a, p, fun v z => (h v).2 fun b q => ?_⟩
  let f := fun x => LinearMap.toContinuousLinearMap ((ad D.L ℝ x).mulVecLin ∘ₗ (LinearMap.range (ad D.L ℝ a).mulVecLin).subtype)
  have matrix_reduction_of_auxiliary_bounds : Continuous fun s : ℝ => f a + s • f b := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨s, s1, s0⟩ := ((((matrix_reduction_of_auxiliary_bounds.tendsto' 0 (f a) ((congrArg (f a + ·) (zero_smul ℝ _)).trans (add_zero _))).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, w, rfl⟩ k
      exact Subtype.ext (sk w k))))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have r := add_mem p (T.smul_mem s q)
  have e := Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.ker (ad D.L ℝ (a + s • b)).mulVecLin) (fun w k =>
    congrArg Subtype.val ((injective_iff_map_eq_zero _).1 s1 ⟨_, w, rfl⟩ (by
      change ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ w + s • ad D.L ℝ b *ᵥ ad D.L ℝ a *ᵥ w = 0
      rw [← smul_mulVec, ← add_mulVec, ← ad_smul_of_comm_ring, ← ad_add_3, mulVec_mulVec, (cm _ r a p).eq, ← mulVec_mulVec,
        show ad D.L ℝ (a + s • b) *ᵥ w = 0 from k, mulVec_zero]))) (not_lt.1 (exi_136 _ r))
  have k : ad D.L ℝ (a + s • b) *ᵥ v = 0 := e.ge (sk v z)
  rw [ad_add_3, ad_smul_of_comm_ring, add_mulVec, sk v z, zero_add, smul_mulVec] at k
  exact (smul_eq_zero.1 k).resolve_left s0
lemma operator_relations_of_anticommutation {𝔱 : RootCorootAxioms D.n} {c : complex_coordinate_condition D.n ℝ} (A : D.SmallRangeSequence 𝔱 c) (h : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) {g : transform_compatible D.n ℂ} (u : IsUnit g)
    (a : SurjectiveParabolicLieEndomorphism D.L g) (f : ∀ t ∈ 𝔱, g *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t)) (Q) (i : PositiveTraceInvolution D Q) (v : complex_coordinate_condition D.n ℂ) : aeval (g *ᵥ v) Q = aeval v Q := by
  have h' : ∀ y, y ∈ derivation_residue_set 𝔱 ↔ ∀ x ∈ derivation_residue_set 𝔱, ad D.L ℝ x *ᵥ y = 0 := fun y => by
    rw [← mem_centralizer_iff_ad_mul_vec_eq_zero, show D.exists_common_valuation_denominator 𝔱 = 𝔱 from Submodule.ext fun z => by simp only [mem_matrix_centralizer_iff, h z, ad_mul_vec_eq_neg_swap z, neg_eq_zero]]
  obtain ⟨b, m, r⟩ := derivation_frame_base_change A.1 A.2.2 h'
  obtain ⟨π, hπ⟩ := (derivation_residue_set 𝔱).subtype.exists_leftInverse_of_injective (derivation_residue_set 𝔱).ker_subtype
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := exists_strict_deriv_exp_action (matrix_to_derivation_polynomial D.L ℝ) (LinearMap.toMatrix' ((derivation_residue_set 𝔱).subtype ∘ₗ π)) b
  simp only [LinearMap.toMatrix'_mulVec, ← ad_eq_structure_matrix] at l1 exists_square_decomposition_of_quartic
  have e := exists_square_decomposition_of_quartic.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun w z => by
      replace z := (l1 w).symm.trans z
      have k := congrArg (ad D.L ℝ b *ᵥ ·) z
      simp only [mulVec_add, mulVec_zero] at k
      rw [show ad D.L ℝ b *ᵥ ((derivation_residue_set 𝔱).subtype ∘ₗ π) w = 0 from (h' _).1 (π w).2 b m, zero_add, ad_mul_vec_eq_neg_swap w, mulVec_neg, neg_eq_zero] at k
      rw [(h' b).1 m w (r w k), add_zero] at z
      exact (congrArg Subtype.val (LinearMap.congr_fun hπ ⟨w, r w k⟩)).symm.trans z)))
  have f' : ∀ t ∈ derivation_residue_set 𝔱, g *ᵥ block_mem_lie_algebra_iff t = block_mem_lie_algebra_iff t := fun t k => (mul_vec_mem_of_generators (W := LinearMap.eqLocus (g.mulVecLin.restrictScalars ℝ ∘ₗ complexify_coordinates _) (complexify_coordinates _))).2 f k
  have o : ∀ᶠ w in map (fun v => exp (ad D.L ℝ v) *ᵥ (b + ((derivation_residue_set 𝔱).subtype ∘ₗ π) v)) (𝓝 0), aeval (g *ᵥ block_mem_lie_algebra_iff w) Q = aeval (block_mem_lie_algebra_iff w) Q :=
    eventually_map.2 (.of_forall fun w => by
      rw [complexify_mul_vec_1]
      exact (((exists_integral_curve_on_compact i).comp u a).chain_of_injective_reindexing _ _).trans ((congrArg (aeval · Q) (f' _ (add_mem m (π w).2))).trans ((exists_integral_curve_on_compact i).chain_of_injective_reindexing _ _).symm))
  rw [e] at o
  obtain ⟨z, ε, e0, o⟩ : ∃ z, ∃ ε > 0, ∀ w ∈ Metric.ball z ε, aeval (g *ᵥ block_mem_lie_algebra_iff w) Q = aeval (block_mem_lie_algebra_iff w) Q :=
    ⟨_, Metric.eventually_nhds_iff_ball.1 o⟩
  have k : ∀ x : complex_coordinate_condition D.n ℂ, eval x (aeval (g.map MvPolynomial.C *ᵥ X) Q - aeval X Q) = aeval (g *ᵥ x) Q - aeval x Q := fun x => by
    rw [map_sub, polynomial_intertwine_of_linear, polynomial_intertwine_of_linear]
    exact congrArg₂ (aeval · Q - aeval · Q) (eval_hom_map_mul_vec (RingHom.id ℂ) g x) (funext MvPolynomial.eval_X)
  refine sub_eq_zero.1 ((k v).symm.trans ((congrArg (eval v) (MvPolynomial.funext_set (q := 0) (fun i => ofReal '' Metric.ball (z i) ε)
    (fun i => (infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)).image Complex.ofReal_injective.injOn) fun x hx => ?_)).trans (map_zero _)))
  choose w tez_100 twm_100 using fun i => hx i trivial
  rw [k, ← show block_mem_lie_algebra_iff w = x from funext twm_100, o w ((dist_pi_lt_iff e0).2 tez_100), sub_self, map_zero]

theorem exists_growth_model_of_invariance (exists_ring_model_of_product_independence : polynomial_family_property_1) : integral_polynomial_condition_5 := fun D C p hp => ⟨fun _ => integral_action_preserves_hypersurface, fun 𝔱 c A h => ⟨fun δ i f => preserves_hypersurface_of_aeval (Rat.castHom ℂ) (operator_relations_of_anticommutation A h
  (((isUnit_iff_isUnit_det δ).2 (is_unit_det_of_ordered_family_iso i)).map (Rat.castHom ℂ).mapMatrix) (map_ad_intertwining _ i.2.2.1) fun t m =>
    (map_matrix_mul_vec_1 (Rat.castHom ℂ) δ t).symm.trans (congrArg _ (f t m))), fun σ w y y' a m k => by
  obtain ⟨b, hb⟩ := exists_compatible_padic_lift (p := p) m
  have norm_bound_operator_action := product_field_automorphism_of_compatible_levels (mk_iff.2 ⟨w, m, hb⟩)
  obtain ⟨e⟩ := IntegralValuations_3.IntegralBases.symplectic_similitude_product_transport p
  let j := e.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])
  have ib : preserves_hypersurface D (matrix_condition_quadratic_update b) := preserves_hypersurface_of_aeval j (operator_relations_of_anticommutation A h (g := b.map (j.comp PadicInt.Coe.ringHom)) (norm_bound_operator_action.1.map (RingHom.mapMatrix _))
    (map_ad_intertwining _ norm_bound_operator_action.2) fun t ht => by
      obtain ⟨d, T, -, d0, hT, -⟩ := exists_common_denominator_pair t t
      have z := exists_ring_model_of_product_independence D C σ c w m T (by
        rw [ad_mul_vec_eq_neg_swap, mem_centralizer_iff_ad_mul_vec_eq_zero.1 ((show D.exists_common_valuation_denominator 𝔱 = 𝔱 from Submodule.ext fun z => by
          simp only [mem_matrix_centralizer_iff, h z, ad_mul_vec_eq_neg_swap z, neg_eq_zero]).symm ▸ A.2.2) _ (rational_cast_mem_real_span (hT ▸ 𝔱.smul_mem _ ht)), neg_zero])
      have map_zeta_ratio_inv_action : b *ᵥ (Int.castRingHom _ ∘ T) = Int.castRingHom _ ∘ T := funext fun i => PadicInt.ext_of_toZModPow.1 fun l => by
        refine (congrFun (map_matrix_mul_vec_1 (PadicInt.toZModPow l) b _) i).trans ?_
        rw [← pow_100, hb, show PadicInt.toZModPow l ∘ Int.castRingHom ℤ_[p] ∘ T = Int.castRingHom _ ∘ T from funext fun i =>
          map_intCast _ _, sum_mul_vec_smul, ← map_matrix_mul_vec_1]
        exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (z _ i weighted_derivative_sequence)).symm.trans (map_intCast _ _).symm
      have determinant_product_equations_of_fintype := (map_matrix_mul_vec_1 (j.comp PadicInt.Coe.ringHom) b _).symm.trans (congrArg _ map_zeta_ratio_inv_action)
      rw [show j.comp PadicInt.Coe.ringHom ∘ Int.castRingHom ℤ_[p] ∘ T = (d : ℂ) • block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t) from funext fun i =>
        (map_intCast _ _).trans (by simpa [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field] using congrArg (Rat.cast : ℚ → ℂ) (congrFun hT i)), mulVec_smul] at determinant_product_equations_of_fintype
      exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') determinant_product_equations_of_fintype)
  have ap : ∀ l, ∃ β ∈ D.norm_kronecker_eq_mul 3, pow_100 l (residue_factors_through_zmod β.1 * b) = pow_100 l a := fun l => by
    obtain ⟨u, k', -⟩ := id k
    obtain ⟨c', v, v1, v2⟩ := (graded_matrix_ring C).tot _ σ y y' u (exists_uniform_theta_exponent (p := p) (j := l)) (dvd_mul_right _ _) k' c A.1
    obtain ⟨β, g, -, r⟩ := (graded_matrix_ring C).aeval_preserves_congruence m (one_mem _) ((analytic_on_complex_ball.P.one_matrix_action c).symm ▸ v1 :)
    have := r _ (exists_uniform_theta_exponent (p := p) (j := l))
    rw [Units.val_one, mul_one] at this
    exact ⟨β, g, by rw [level_reduction_eq_of_congruence k k' exists_uniform_theta_exponent (dvd_mul_left _ _) (conjugate_period_lattice_trans (is_symm_congr v2) this), map_mul, map_mul, integral_matrix_residue_bound,
      level_reduction_eq_of_congruence (mk_iff.2 ⟨w, m, hb⟩) m exists_uniform_theta_exponent (dvd_mul_left _ 3) conjugate_period_lattice_refl]⟩
  choose β g r using ap
  have t : Tendsto (fun l => residue_factors_through_zmod (β l).1 * b) atTop (𝓝 a) := tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun k' =>
    tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (norm_nonneg _), fun ε e =>
      (exists_level_controlling_entry_distances e).elim fun l q => (eventually_ge_atTop l).mono fun i c => q _ _ (different_bound_eq_of_congruence c (r i)) k k'⟩)
  refine preserves_hypersurface_of_eval_invariant fun Q i x => ?_
  have c : Continuous fun g : transform_compatible D.n ℤ_[p] => aeval (matrix_condition_quadratic_update g *ᵥ x) Q := by
    simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    exact (MvPolynomial.continuous_eval _).comp ((continuous_id.matrix_map continuous_subtype_val).matrix_mulVec continuous_const)
  refine tendsto_nhds_unique_of_eventuallyEq ((c.tendsto a).comp t) tendsto_const_nhds (.of_forall fun l => ?_)
  refine Eq.trans (congrArg (aeval · Q) ?_) ((integral_action_preserves_hypersurface (g l) Q i _ (Rat.castHom ℚ_[p]) _).trans (ib Q i _ (RingHom.id _) x))
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ x) ((Matrix.map_mul (f := PadicInt.Coe.ringHom)).trans (congrArg (· * _) (Matrix.ext fun _ _ =>
    (map_intCast PadicInt.Coe.ringHom _).trans (Rat.cast_intCast _).symm)))⟩⟩

end finite_scale_index.IntegralExtensions.M
