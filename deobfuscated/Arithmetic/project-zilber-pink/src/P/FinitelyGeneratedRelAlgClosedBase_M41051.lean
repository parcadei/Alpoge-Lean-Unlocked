import P.ParabolicLieAutomorphismExpOfNilpotent_M60406
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MinimalPolynomialRelations
open Matrix finite_scale_index.L finite_scale_index.RankedValueSpace.NilpotentExponentials Polynomial
open finite_scale_index.growth_subalgebra.coordinate_relation_set (exists_nilpotent_log_of_unipotent family_count_of_projector_bound)
open IsNilpotent (exp)
variable {n ρ : ℕ} {L : IntegralLieBracket n} {R : Type} [CommRing R]
section
variable {V A : Type} [AddCommGroup V] [Module R V] [Ring A] [Algebra R A] {Φ : A →ₗ[R] Module.End R V}
variable (Φ) in
structure CommutingMultiplicative : Prop where
  one : Φ 1 = 1
  mul : ∀ {a b}, Commute a b → Φ (a * b) = Φ a * Φ b
theorem CommutingMultiplicative.pow (h : CommutingMultiplicative Φ) (a) (k : ℕ) : Φ (a ^ k) = Φ a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ k ih => rw [pow_succ, pow_succ, h.mul ((Commute.refl a).pow_left k), ih]
theorem CommutingMultiplicative.aeval_zero_of_universal_vanishing (h : CommutingMultiplicative Φ) {a} (n : IsNilpotent a) : IsNilpotent (Φ a) := n.imp fun k e => by rw [← h.pow, e, map_zero]
variable [Module ℚ A] [Module ℚ (Module.End R V)]
theorem CommutingMultiplicative.ex (h : CommutingMultiplicative Φ) {a} (n : IsNilpotent a) : Φ (exp a) = exp (Φ a) := by
  obtain ⟨k, e⟩ := n
  rw [IsNilpotent.exp_eq_sum e, IsNilpotent.exp_eq_sum (k := k) (by rw [← h.pow, e, map_zero]), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_rat_smul, h.pow]
theorem nilpotent_apply_eq_of_exp_eq {a b : Module.End R V} (c : Commute a b) (nonarchimedean_sum_le_one_mul : IsNilpotent a) (nb : IsNilpotent b) {β : V}
    (h : exp a β = exp b β) : a β = b β := by
  have power_growth_estimate_of_le_pow := c.isNilpotent_sub nonarchimedean_sum_le_one_mul nb
  rw [← add_sub_cancel b a, IsNilpotent.exp_add_of_commute (c.symm.sub_right rfl) nb power_growth_estimate_of_le_pow, Module.End.mul_apply] at h
  replace h := ((Module.End.isUnit_iff _).1 nb.isUnit_exp).1 h
  obtain ⟨d, e, k⟩ := family_count_of_projector_bound power_growth_estimate_of_le_pow
  rw [e, mul_assoc, (k _ rfl).eq, ← mul_assoc, add_assoc, ← one_add_mul, LinearMap.add_apply, Module.End.one_apply, add_eq_left] at h
  exact sub_eq_zero.1 (((Module.End.isUnit_iff _).1 ((k _ rfl).isNilpotent_mul_right power_growth_estimate_of_le_pow).isUnit_one_add).1
    (h.trans (map_zero _).symm) : (a - b) β = 0)
end
abbrev OrbitChartFamily (n : ℕ) (R : Type) [CommRing R] := complex_coordinate_condition n R →ₗ[R] transform_compatible n R
def left_mul_linear_map : transform_compatible n R →ₗ[R] Module.End R (OrbitChartFamily n R) := LinearMap.mk₂ R (fun A β => LinearMap.mulLeft R A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def mem_theta_addition_law_iff : transform_compatible n R →ₗ[R] Module.End R (OrbitChartFamily n R) := LinearMap.mk₂ R (fun A β => LinearMap.mulRight R A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def ad_commutes_with_local_operators : transform_compatible n R →ₗ[R] Module.End R (OrbitChartFamily n R) := LinearMap.mk₂ R (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem left_mul_apply (A : transform_compatible n R) (β x) : left_mul_linear_map A β x = A * β x := rfl
theorem right_mul_apply (A : transform_compatible n R) (β x) : mem_theta_addition_law_iff A β x = β x * A := rfl
theorem matrix_pullback_apply (A : transform_compatible n R) (β x) : ad_commutes_with_local_operators A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem eq_of_agree_on_eigenspaces {a b : Module.End R (OrbitChartFamily n R)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem minimal_polynomial_matrix_identity : CommutingMultiplicative (left_mul_linear_map (n := n) (R := R)) := ⟨eq_of_agree_on_eigenspaces fun _ _ => by rw [left_mul_apply, one_mul]; rfl, fun _ => eq_of_agree_on_eigenspaces fun _ _ => by
  simp only [Module.End.mul_apply, left_mul_apply, mul_assoc]⟩
theorem differential_matrix_identity_1 : CommutingMultiplicative (mem_theta_addition_law_iff (n := n) (R := R)) := ⟨eq_of_agree_on_eigenspaces fun _ _ => by rw [right_mul_apply, mul_one]; rfl, fun c => eq_of_agree_on_eigenspaces fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, right_mul_apply, mul_assoc]⟩
theorem matrix_difference_condition : CommutingMultiplicative (ad_commutes_with_local_operators (n := n) (R := R)) := ⟨eq_of_agree_on_eigenspaces fun _ _ => by rw [matrix_pullback_apply, one_mulVec]; rfl, fun c => eq_of_agree_on_eigenspaces fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, matrix_pullback_apply, mulVec_mulVec]⟩
theorem left_mul_commutes_with_right_action (a b : transform_compatible n R) : Commute (left_mul_linear_map a) (ad_commutes_with_local_operators b) :=
  show left_mul_linear_map a * ad_commutes_with_local_operators b = ad_commutes_with_local_operators b * left_mul_linear_map a from eq_of_agree_on_eigenspaces fun _ _ => by simp only [Module.End.mul_apply, left_mul_apply, matrix_pullback_apply]
theorem left_mul_commutes_with_matrix_operator (a b : transform_compatible n R) : Commute (left_mul_linear_map a) (mem_theta_addition_law_iff b) :=
  show left_mul_linear_map a * mem_theta_addition_law_iff b = mem_theta_addition_law_iff b * left_mul_linear_map a from eq_of_agree_on_eigenspaces fun _ _ => by simp only [Module.End.mul_apply, left_mul_apply, right_mul_apply, mul_assoc]
theorem local_operators_commute (a b : transform_compatible n R) : Commute (ad_commutes_with_local_operators a) (mem_theta_addition_law_iff b) :=
  show ad_commutes_with_local_operators a * mem_theta_addition_law_iff b = mem_theta_addition_law_iff b * ad_commutes_with_local_operators a from eq_of_agree_on_eigenspaces fun _ _ => by simp only [Module.End.mul_apply, right_mul_apply, matrix_pullback_apply]
section
variable (u : IsUnit (scaled_mul_mem_filtration L R).det)
include u
theorem rep (φ : complex_coordinate_condition n R →ₗ[R] R) : ∃ y, ∀ x, x ⬝ᵥ scaled_mul_mem_filtration L R *ᵥ y = φ x := ⟨(scaled_mul_mem_filtration L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem paired_bounds_of_parity_reduction {δ : transform_compatible n R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) : ∃ y, δ = ad L R y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ matrix_to_derivation_polynomial L R)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (exists_endomorphism_of_transcendence_basis fun a b => ?_)⟩
  have : _ = (ad L R (ad L R b *ᵥ a) * δ).trace := e (ad L R b *ᵥ a)
  rw [dot_killing_mul_vec_eq_trace_2, ad_mul_vec_eq_commutator] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, d, ad_mul_vec_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm
end
def FinitelyGeneratedRelAlgClosedBase (ρ : ℕ) (M : transform_compatible n R) : Prop :=
  ∀ (P : Matrix (Fin (ρ + 1)) (Fin n) R) (Q : Matrix (Fin n) (Fin (ρ + 1)) R), (P * M * Q).det = 0
theorem FinitelyGeneratedRelAlgClosedBase.mul {M : transform_compatible n R} (h : FinitelyGeneratedRelAlgClosedBase ρ M) (U V : transform_compatible n R) : FinitelyGeneratedRelAlgClosedBase ρ (U * M * V) := fun P Q => by
  simpa only [Matrix.mul_assoc] using h (P * U) (V * Q)
theorem rank_bound_mul (B : Matrix (Fin n) (Fin ρ) R) (C : Matrix (Fin ρ) (Fin n) R) : FinitelyGeneratedRelAlgClosedBase ρ (B * C) := fun P Q => by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc]
  generalize P * B = A, C * Q = A'
  rw [show A * A' = (of fun i => (Fin.cons 0 (A i) : Fin (ρ + 1) → R)) * of (Fin.cons 0 A' : Fin (ρ + 1) → Fin (ρ + 1) → R) by
    ext i k; simp [mul_apply, Fin.sum_univ_succ]; rfl, det_mul, det_eq_zero_of_column_eq_zero 0 fun _ => rfl, zero_mul]
variable (L ρ) in
def EquivariantDomainMap (h : complex_coordinate_condition n R) : Prop := ∃ (S : transform_compatible n R) (B : Matrix (Fin n) (Fin ρ) R) (C : Matrix (Fin ρ) (Fin n) R), ad L R h = B * C ∧
  ∀ i, ad L R ((1 - ad L R h * S)ᵀ i) * (1 - ad L R h * S) = 0 ∧ ad L R ((1 - ad L R h * S)ᵀ i) *ᵥ h = 0
variable {h : complex_coordinate_condition n R} {g g' : transform_compatible n R}
theorem EquivariantDomainMap.map (r : EquivariantDomainMap ρ L h) {R' : Type} [CommRing R'] (φ : R →+* R') : EquivariantDomainMap ρ L (φ ∘ h) := by
  obtain ⟨S, B, C, e, c⟩ := r
  refine ⟨φ.mapMatrix S, B.map φ, C.map φ, by rw [← map_matrix_ad, e, RingHom.mapMatrix_apply, Matrix.map_mul], fun i => ?_⟩
  rw [← map_matrix_ad φ h, ← map_mul, ← map_one φ.mapMatrix, ← map_sub,
    show (φ.mapMatrix (1 - ad L R h * S))ᵀ i = φ ∘ (1 - ad L R h * S)ᵀ i from rfl, ← map_matrix_ad, ← map_mul, NilpotentExponentials.map_matrix_mul_vec, (c i).1, (c i).2]
  exact ⟨map_zero _, funext fun _ => map_zero φ⟩
theorem exists_dual_coordinate_expansion {ε : R} (e : ε * ε = 0) {M N : transform_compatible (ρ + 1) R} (a : ∀ i, M i 0 = 0) (b : ∀ i j, M i (Fin.succ j) = (1 : transform_compatible _ R) i j.succ)
    (c : ∀ i, N i 0 = (1 : transform_compatible _ R) i 0) (z : (M + ε • N).det = 0) : ε = 0 := by
  rw [show M + ε • N = (1 + ε • N) * diagonal (Fin.cons ε fun _ => 1) from Matrix.ext fun i j => by
    rw [mul_diagonal, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine j.cases ?_ fun j => by rw [b, Fin.cons_succ, mul_one]
    rw [a, c, Fin.cons_zero]
    linear_combination -(1 : transform_compatible _ R) i 0 * e, det_mul, ((isUnit_iff_isUnit_det _).1 (IsNilpotent.isUnit_one_add
      ⟨2, by rw [_root_.smul_pow, sq ε, e, zero_smul]⟩)).mul_right_eq_zero] at z
  simpa [Fin.prod_univ_succ] using z
variable (L) in
def admits_polynomial_path_from_one (g : transform_compatible n R) : Prop := ∃ Y : transform_compatible n R[X], SurjectiveParabolicLieEndomorphism L (1 + (X : R[X]) • Y) ∧ (evalRingHom 1).mapMatrix (1 + (X : R[X]) • Y) = g
theorem admits_polynomial_path_from_one.mul : admits_polynomial_path_from_one L g → admits_polynomial_path_from_one L g' → admits_polynomial_path_from_one L (g * g') := fun ⟨Y, a, b⟩ ⟨Y', a', b'⟩ => ⟨Y + (1 + (X : R[X]) • Y) * Y', by
  rw [smul_add, ← add_assoc, ← mul_smul_comm, ← mul_one_add, map_mul, b, b']
  exact ⟨a.mul a', rfl⟩⟩
variable [Algebra ℚ R]
theorem exp_ad_preserves_lie_structure {y : complex_coordinate_condition n R} (z : IsNilpotent (ad L R y)) : admits_polynomial_path_from_one L (exp (ad L R y)) := by
  have z' : IsNilpotent (ad L R[X] ((X : R[X]) • C ∘ y)) := by rw [ad_smul_of_comm_ring, ← map_matrix_ad]; exact (z.map _).smul _
  obtain ⟨c, e, -⟩ := family_count_of_projector_bound z'
  refine ⟨ad L R[X] (C ∘ y) * (1 + ad L R[X] ((X : R[X]) • C ∘ y) * c), ?_⟩
  rw [← smul_mul_assoc, ← ad_smul_of_comm_ring, mul_one_add, ← add_assoc, ← mul_assoc, ← e, z'.map_exp, map_matrix_ad]
  exact ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad z', congrArg (fun v => exp (ad L R v)) (funext fun i => by simp)⟩
theorem uniform_bound_of_projective_generators (M : transform_compatible n R[X]) (k : ∀ (R' : Type) [CommRing R'] [Algebra ℚ R'] (π : R[X] →+* R'), IsNilpotent (π X) →
    FinitelyGeneratedRelAlgClosedBase ρ (π.mapMatrix M)) : FinitelyGeneratedRelAlgClosedBase ρ ((evalRingHom 1).mapMatrix M) := fun P Q => by
  have z : (P.map C * M * Q.map C).det = 0 := Polynomial.ext fun N => X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      exact k _ _ ⟨N + 1, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩ _ _)))
    N N.lt_succ_self
  have := congrArg (evalRingHom 1) z
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, map_zero,
    show evalRingHom (1 : R) ∘ C = id from funext fun _ => eval_C, Matrix.map_id, Matrix.map_id] at this
theorem rank_bound_ad (r : EquivariantDomainMap ρ L h) (x : complex_coordinate_condition n R) : FinitelyGeneratedRelAlgClosedBase ρ (ad L R x) := by
  have := uniform_bound_of_projective_generators (ρ := ρ) (ad L R[X] (C ∘ h + (X : R[X]) • C ∘ (x - h))) fun R' _ _ π ⟨j, z⟩ => by
    obtain ⟨S, B, B', e, c⟩ := r.map (π.comp C)
    choose m hm using fun i => lift (c i).1 (c i).2 j 0 (by rwa [zero_add]) 0 (π.comp C ∘ (x - h)) (mulVec_zero _)
    rw [map_matrix_ad, show π ∘ (C ∘ h + (X : R[X]) • C ∘ (x - h)) = π.comp C ∘ h + π X • 0 + π X ^ (0 + 1) • π.comp C ∘ (x - h) from
      funext fun i => by simp]
    generalize ad L R' (π.comp C ∘ h + π X • 0 + π X ^ (0 + 1) • π.comp C ∘ (x - h)) = A at hm
    have k : A * (1 - ad L R' (π.comp C ∘ h) * S + π X • (of m)ᵀ) = 0 := Matrix.ext fun a i => congrFun (hm i) a
    obtain ⟨V, hV⟩ := (IsNilpotent.isUnit_one_add (r := π X • (of m)ᵀ) ⟨j, by rw [_root_.smul_pow, z, zero_smul]⟩).exists_right_inv
    rw [sub_add_eq_add_sub, mul_sub, sub_eq_zero, e] at k
    have := (rank_bound_mul B B').mul A (S * V)
    rwa [← mul_assoc, mul_assoc A, ← k, mul_assoc, hV, mul_one] at this
  rwa [map_matrix_ad, show evalRingHom 1 ∘ (C ∘ h + (X : R[X]) • C ∘ (x - h)) = x from funext fun i => by simp] at this
variable (u : (scaled_mul_mem_filtration L ℚ).det ≠ 0) (r : EquivariantDomainMap ρ L h)
include u r
theorem rank_bound_nilpotent_automorphism (a : SurjectiveParabolicLieEndomorphism L (1 + g)) (z : IsNilpotent g) : FinitelyGeneratedRelAlgClosedBase ρ g := by
  obtain ⟨k, z⟩ := z
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, -⟩ := exists_nilpotent_log_of_unipotent k g (by rw [pow_succ, z, zero_mul])
  have q := nilpotent_apply_eq_of_exp_eq ((left_mul_commutes_with_right_action N N).add_right (left_mul_commutes_with_matrix_operator N N)) (minimal_polynomial_matrix_identity.aeval_zero_of_universal_vanishing n1) ((local_operators_commute N N).isNilpotent_add (matrix_difference_condition.aeval_zero_of_universal_vanishing n1) (differential_matrix_identity_1.aeval_zero_of_universal_vanishing n1))
    (β := matrix_to_derivation_polynomial L R) (by
      rw [IsNilpotent.exp_add_of_commute (local_operators_commute N N) (matrix_difference_condition.aeval_zero_of_universal_vanishing n1) (differential_matrix_identity_1.aeval_zero_of_universal_vanishing n1), ← minimal_polynomial_matrix_identity.ex n1, ← matrix_difference_condition.ex n1, ← differential_matrix_identity_1.ex n1, power_growth_estimate_of_le_pow]
      exact LinearMap.ext fun x => by rw [Module.End.mul_apply, left_mul_apply, matrix_pullback_apply, right_mul_apply]; exact a x)
  obtain ⟨y, rfl⟩ := paired_bounds_of_parity_reduction (L := L) (δ := N) (by
    rw [show scaled_mul_mem_filtration L R = (algebraMap ℚ R).mapMatrix (scaled_mul_mem_filtration L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm,
      ← RingHom.map_det]
    exact u.isUnit.map _) fun x => eq_sub_of_add_eq (by
      have := (LinearMap.congr_fun q x).symm
      rwa [LinearMap.add_apply, LinearMap.add_apply, left_mul_apply, matrix_pullback_apply, right_mul_apply] at this)
  obtain ⟨c, e, -⟩ := family_count_of_projector_bound n1
  rw [power_growth_estimate_of_le_pow, add_assoc, add_right_inj, mul_assoc, ← mul_one_add] at e
  rw [e, ← one_mul (ad L R y * _), ← mul_assoc]
  exact (rank_bound_ad r y).mul _ _
theorem rank_bound_sub_identity (p : admits_polynomial_path_from_one L g) : FinitelyGeneratedRelAlgClosedBase ρ (g - 1) := by
  obtain ⟨Y, a, rfl⟩ := p
  rw [map_add, map_one, add_sub_cancel_left]
  refine uniform_bound_of_projective_generators _ fun R' _ _ π ⟨j, z⟩ => rank_bound_nilpotent_automorphism u (r.map (π.comp C)) (by simpa only [map_add, map_one] using map_ad_intertwining π a) ⟨j, ?_⟩
  rw [show π.mapMatrix ((X : R[X]) • Y) = π X • π.mapMatrix Y from Matrix.ext fun _ _ => map_mul π _ _, _root_.smul_pow, z, zero_smul]
omit u r
variable {F : Type} [Field F]
theorem exists_inner_inverse_of_separable {M : transform_compatible n F} (s : (minpoly F M).Separable) : ∃ S, M * (1 - M * S) = 0 := by
  obtain ⟨q, ⟨a, b, e⟩, z⟩ : ∃ q : F[X], IsCoprime X q ∧ aeval M (X * q) = 0 := by
    by_cases d : X ∣ minpoly F M
    · obtain ⟨q, e⟩ := d
      exact ⟨q, (e ▸ s).isCoprime, e ▸ minpoly.aeval F M⟩
    · exact ⟨_, irreducible_X.coprime_iff_not_dvd.2 d, by rw [map_mul, minpoly.aeval, mul_zero]⟩
  have := congrArg (aeval M) (show X * (1 - X * a) = b * (X * q) by linear_combination -X * e)
  rw [map_mul _ b, z, mul_zero, map_mul, map_sub, map_one, map_mul, aeval_X] at this
  exact ⟨_, this⟩
theorem factorial_mem_prime_of_log_norm_bound (M : transform_compatible n F) : ∃ (B : Matrix (Fin n) (Fin M.rank) F) (C : Matrix (Fin M.rank) (Fin n) F), M = B * C := by
  let β := (Module.finBasis F (LinearMap.range M.mulVecLin)).equivFun
  refine ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ β.symm.toLinearMap),
    LinearMap.toMatrix' (β.toLinearMap ∘ₗ M.mulVecLin.rangeRestrict), ?_⟩
  refine (LinearMap.toMatrix'_toLin' M).symm.trans (.trans (congrArg _ (LinearMap.ext fun x => ?_)) (LinearMap.toMatrix'_comp _ _))
  exact (congrArg Subtype.val (β.symm_apply_apply (M.mulVecLin.rangeRestrict x))).symm
open LinearMap Module in
theorem valuation_comparison_of_linear_forms {M H A : transform_compatible n F} (a : H * A = 0) (i : ∀ v, M ^ n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) {c : complex_coordinate_condition n F} (c0 : c ≠ 0)
    (k : M *ᵥ c = 0) : ∃ (P : Matrix (Fin (H.rank + 1)) (Fin n) F) (q : Fin H.rank → complex_coordinate_condition n F), P *ᵥ c = Pi.single 0 1 ∧
      ∀ j, P *ᵥ M *ᵥ q j = Pi.single j.succ 1 := by
  have valuation_specialization_of_integral_generator : ∀ j v, M ^ (n + j) *ᵥ v = 0 → M ^ n *ᵥ v = 0 := fun j v z => by
    have := End.ker_pow_eq_ker_pow_finrank_of_le (f := toLin' M) (m := n + j) (by simp)
    rw [finrank_fin_fun, ← toLin'_pow, ← toLin'_pow] at this
    exact this.le z
  have d1 := finrank_le_finrank_of_injective (f := (A.mulVecLin.domRestrict (ker (M ^ (n + 1)).mulVecLin)).codRestrict
    (ker H.mulVecLin) fun v => (mulVec_mulVec v.1 H A).trans (by rw [a, zero_mulVec])) ((injective_iff_map_eq_zero _).2
      fun v z => Subtype.ext (i v (valuation_specialization_of_integral_generator 1 v v.2) (congrArg Subtype.val z)))
  have d2 := finrank_range_add_finrank_ker H.mulVecLin
  have d3 := finrank_range_add_finrank_ker (M ^ (n + 1)).mulVecLin
  obtain ⟨p, hp⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := range (M ^ (n + 1)).mulVecLin) (n := H.rank)
    (by rw [Matrix.rank]; omega)
  choose w hw using fun j => (p j).2
  have li := (hp.map' _ (Submodule.ker_subtype _)).finCons (x := c) fun m => by
    obtain ⟨v, e⟩ := Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (p j).2) m
    rw [mulVecLin_apply] at e
    exact c0 (by rw [← e, pow_succ', ← mulVec_mulVec, valuation_specialization_of_integral_generator 2 v (by rw [pow_succ', ← mulVec_mulVec, e, k]), mulVec_zero])
  obtain ⟨l, hl⟩ := (Fintype.linearCombination F _).exists_leftInverse_of_injective
    (ker_eq_bot.2 li.fintypeLinearCombination_injective)
  have t := fun j => LinearMap.congr_fun hl (Pi.single j 1)
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, id_apply] at t
  exact ⟨toMatrix' l, fun j => M ^ n *ᵥ w j, (toMatrix'_mulVec _ _).trans (t 0), fun j => (toMatrix'_mulVec _ _).trans
    (.trans (congrArg l (by rw [mulVec_mulVec, ← pow_succ']; exact hw j)) (t j.succ))⟩

theorem algebraic_subalgebra_bound : prime_matrix_bound_condition_1 := fun D F _ _ g A h i s norm_bound_operator_action hA inj a b ga gb => by_contra fun c0 => by
  obtain ⟨R, _, _, ψ, ε, e0, e⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (_ : AlgebraicClosure F →+* R) (ε : R),
      ε ≠ 0 ∧ ε * ε = 0 := ⟨DualNumber (AlgebraicClosure F), _, inferInstance, algebraMap _ _, DualNumber.eps,
    fun z => one_ne_zero (congrArg TrivSqZeroExt.snd z), DualNumber.eps_mul_eps⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp (algebraMap F _) := ⟨_, rfl⟩
  have p : ∀ x ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad D.L (AlgebraicClosure F) x) ∧ u = exp (ad D.L (AlgebraicClosure F) x)},
      SurjectiveParabolicLieEndomorphism D.L x ∧ admits_polynomial_path_from_one D.L (ψ.mapMatrix x) := fun x m => by
    induction m using Submonoid.closure_induction with
    | mem _ m =>
      obtain ⟨y, z, rfl⟩ := m
      exact ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad z, by rw [z.map_exp, map_matrix_ad]; exact exp_ad_preserves_lie_structure (map_matrix_ad ψ y ▸ z.map _)⟩
    | one => exact ⟨fun _ => by simp, 0, fun _ => by simp, by simp⟩
    | mul _ _ _ _ p q => exact ⟨p.1.mul q.1, by rw [map_mul]; exact p.2.mul q.2⟩
  obtain ⟨p1, p2⟩ := p _ i
  have gc : g *ᵥ ad D.L F a *ᵥ b = ad D.L F a *ᵥ b := (algebraMap F (AlgebraicClosure F)).injective.comp_left (by
    have := p1.exists_integral_commutator_expansion (algebraMap F _ ∘ a) (algebraMap F _ ∘ b)
    simpa only [← RingHom.mapMatrix_apply, ← map_matrix_ad, NilpotentExponentials.map_matrix_mul_vec, ga, gb] using this)
  obtain ⟨S, hS⟩ := exists_inner_inverse_of_separable s
  obtain ⟨B, B', f⟩ := factorial_mem_prime_of_log_norm_bound (ad D.L F h)
  have dot_product_ad_eq : ∀ j, ad D.L F h *ᵥ (1 - ad D.L F h * S)ᵀ j = 0 := fun j => funext fun x => congrFun (congrFun hS x) j
  have r : EquivariantDomainMap _ D.L h := ⟨S, B, B', f, fun j => ⟨Matrix.ext fun x k => congrFun (norm_bound_operator_action _ _ (dot_product_ad_eq j) (dot_product_ad_eq k)) x,
    by rw [ad_mul_vec_eq_neg_swap, dot_product_ad_eq, neg_zero]⟩⟩
  obtain ⟨P, q, q0, bracket_quadratic_form_le⟩ := valuation_comparison_of_linear_forms hA inj c0 (by rw [sub_mulVec, gc, one_mulVec, sub_self])
  have z : ad D.L R (ε • φ ∘ a) ^ 2 = 0 := by rw [ad_smul_of_comm_ring, _root_.smul_pow, sq ε, e, zero_smul]
  obtain ⟨c, x, -⟩ := family_count_of_projector_bound ⟨2, z⟩
  have k := rank_bound_sub_identity (killing_det_ne_zero D.mem) (r.map φ) (p2.mul (exp_ad_preserves_lie_structure ⟨2, z⟩)) (P.map φ) ((of (Fin.cons b q))ᵀ.map φ)
  rw [x, ← sq, z, zero_mul, add_zero, show ψ.mapMatrix (g.map _) = φ.mapMatrix g from hφ ▸ rfl, mul_one_add, add_sub_right_comm,
    ad_smul_of_comm_ring, mul_smul_comm, ← map_matrix_ad, ← map_mul, ← map_one φ.mapMatrix, ← map_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at k
  have t : ∀ (M : transform_compatible D.n F) x j, (P * M * (of (Fin.cons b q))ᵀ).map φ x j = φ ((P *ᵥ M *ᵥ (Fin.cons b q : _ → complex_coordinate_condition D.n F) j) x) :=
    fun M x j => by rw [mulVec_mulVec]; rfl
  refine e0 (exists_dual_coordinate_expansion e (fun x => ?_) (fun x j => ?_) (fun x => ?_) k)
  · rw [t, Fin.cons_zero, sub_mulVec, gb, one_mulVec, sub_self, mulVec_zero, Pi.zero_apply, map_zero]
  · rw [t, Fin.cons_succ, bracket_quadratic_form_le, Pi.single_apply, one_apply, apply_ite φ, map_one, map_zero]
  · rw [t, Fin.cons_zero, ← mulVec_mulVec b, gc, q0, Pi.single_apply, one_apply, apply_ite φ, map_one, map_zero]

end finite_scale_index.RankedValueSpace.MinimalPolynomialRelations
