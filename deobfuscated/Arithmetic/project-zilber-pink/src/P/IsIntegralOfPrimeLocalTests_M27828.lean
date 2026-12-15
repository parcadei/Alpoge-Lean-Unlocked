import P.AlgebraicRelationOfCofiniteSpecializat_M74626
import P.FieldRangeLeOfRatiosGenerate_M08990

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.R
open period_coordinate_list.E
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open MvPolynomial (eval₂Hom eval₂Hom_X' X)
open TrivSqZeroExt (inl inr)
open scoped TensorProduct

variable {p n : ℕ} {R S T A B σ : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
abbrev ev (t : σ → R) : MvPolynomial σ ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem int_polynomial_hom_ext {g g' : MvPolynomial σ ℤ →+* R} (h : ∀ i, g (X i) = g' (X i)) : g = g' := MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) h
theorem map_witt_eval_1 (φ : R →+* A) (t : σ → R) : φ.comp (ev t) = ev (φ ∘ t) := int_polynomial_hom_ext (by simp)
theorem etale_comp_2 {f : A →+* B} {g : B →+* T} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale := RingHom.Etale.stableUnderComposition _ _ a b
theorem etale_specialization_of_relations {f : A →+* B} (h : f.Etale) : SplitInvariantFrame p f := by algebraize [f]; exact is_integral_of_bounded_theta_hom
theorem etale_map_regular {f : A →+* B} (h : f.Etale) {a : A} (r : IsRegular a) : IsRegular (f a) := by algebraize [f]; exact is_regular_algebra_map_of_flat r
theorem integral_of_weighted_coordinates {f : S →+* R} (h : f.Etale) (ε : B →+* A) (s : Function.Surjective ε) (k : IsAdicComplete (RingHom.ker ε) B) (x : S →+* B)
    (z : R →+* A) (e : z.comp f = ε.comp x) : ∃ θ : R →+* B, (∀ a, ε (θ a) = z a) ∧ θ.comp f = x := by
  algebraize [f, x]
  let r := RingHom.quotientKerEquivOfSurjective s
  obtain ⟨ψ, e'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := S) (I := RingHom.ker ε)
    ⟨r.symm.toRingHom.comp z, fun a => r.symm_apply_eq.2 (DFunLike.congr_fun e a)⟩
  exact ⟨ψ, fun u => (r.symm_apply_eq.1 (DFunLike.congr_fun e' u).symm).symm, ψ.comp_algebraMap⟩
theorem hom_eq_of_congruent_lifts {f : S →+* R} (h : f.Etale) {J : Ideal B} (k : IsHausdorff J B) {g g' : R →+* B} (e : g.comp f = g'.comp f)
    (m : ∀ a, g a - g' a ∈ J) : g = g' := by
  algebraize [f, g.comp f]
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext_of_iInf (R := S) (g₁ := ⟨g, fun _ => rfl⟩)
    (g₂ := ⟨g', fun r => (DFunLike.congr_fun e r).symm⟩) J (by simpa using k.iInf_pow_smul) fun z => Ideal.Quotient.eq.2 (m z))
theorem derivation_power_series_map_add (e : B ≃+ (σ → A)) (c : IsAdicComplete (I p A) A) : IsAdicComplete (I p B) B := by
  have a : ∀ {B : Type} [CommRing B] n (x y : B), x ≡ y [SMOD (I p B ^ n • ⊤ : Submodule B B)] ↔ ∃ w, x - y = p ^ n • w := fun n x y => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [nsmul_eq_mul, Nat.cast_pow]; rfl
  have b : ∀ n (x y : B), x ≡ y [SMOD (I p B ^ n • ⊤ : Submodule B B)] ↔ ∀ i, e x i ≡ e y i [SMOD (I p A ^ n • ⊤ : Submodule A A)] :=
    fun n x y => by
      simp only [a]
      refine ⟨fun ⟨w, h⟩ i => ⟨e w i, by rw [← Pi.sub_apply, ← map_sub, h, map_nsmul]; rfl⟩, fun h => ?_⟩
      choose w h using h
      exact ⟨e.symm w, e.injective (by rw [map_sub, map_nsmul, e.apply_symm_apply]; exact funext h)⟩
  refine (isAdicComplete_iff _ _).2 ⟨⟨fun x h => e.map_eq_zero_iff.1 (funext fun i => c.toIsHausdorff.haus _ fun n => by
    simpa using (b n x 0).1 (h n) i)⟩, ⟨fun f h => ?_⟩⟩
  choose L hL using fun i => c.toIsPrecomplete.prec (f := fun n => e (f n) i) fun l => (b _ _ _).1 (h l) i
  exact ⟨e.symm L, fun n => (b _ _ _).2 fun i => by rw [e.apply_symm_apply]; exact hL i n⟩
theorem exi_102 {g : A →+* B} (h : g.Etale) {P Q : Ideal B} (a : P.IsPrime) (b : Q.IsPrime) (l : P ≤ Q) (l' : Q.comap g ≤ P.comap g) : P = Q := by
  algebraize [g]
  exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) P Q l (le_antisymm (Ideal.comap_mono l) l')
theorem hypersurface_bound_of_jacobian [IsDomain B] {g : A →+* B} (h : g.Etale) {f : B} (n : f ≠ 0) : ∃ a, g a ≠ 0 ∧ f ∣ g a := by_contra fun q => by
  obtain ⟨Q, b, l, d⟩ := Ideal.exists_le_prime_disjoint (span {f}) (((nonZeroDivisors B).comap g).map g) (Set.disjoint_left.2 (by
    rintro _ m ⟨a, b, rfl⟩
    exact q ⟨a, nonZeroDivisors.ne_zero b, Ideal.mem_span_singleton.1 m⟩))
  exact n ((exi_102 h Ideal.isPrime_bot b bot_le fun a m => by_contra fun z =>
    Set.disjoint_left.1 d m ⟨a, mem_nonZeroDivisors_of_ne_zero z, rfl⟩).ge (l (Ideal.mem_span_singleton_self f)))
theorem isi_100 [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] {f : A →+* B} (h : f.Etale) : IsIntegrallyClosed B := by
  algebraize [f]
  let K := FractionRing A
  have : IsFractionRing B (B ⊗[A] K) := (IsLocalization.iff_of_le_of_exists_dvd (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) _
    (by rintro _ ⟨a, m, rfl⟩; exact (etale_map_regular h (isRegular_iff_mem_nonZeroDivisors.2 m)).mem_nonZeroDivisors) fun b m =>
      let ⟨a, a1, a2⟩ := hypersurface_bound_of_jacobian h (nonZeroDivisors.ne_zero m)
      ⟨_, ⟨a, mem_nonZeroDivisors_of_ne_zero fun e => a1 (e ▸ map_zero f), rfl⟩, a2⟩).1 inferInstance
  refine (isIntegrallyClosed_iff (B ⊗[A] K)).2 fun {z} i => ?_
  obtain ⟨x, e⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := B) (B := K)).2 ⟨z, i⟩
  obtain rfl := congrArg Subtype.val e
  clear e i
  induction x with
  | add x y a b => rw [map_add]; exact (algebraMap B (B ⊗[A] K)).range.add_mem a b
  | tmul b a =>
    obtain ⟨a', e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral a.2
    refine ⟨a' • b, ?_⟩
    show (a' • b) ⊗ₜ 1 = b ⊗ₜ a.1
    rw [TensorProduct.smul_tmul, ← e, Algebra.algebraMap_eq_smul_one]
theorem prime_quotient_substitution_relations (c : BoundedMatrixComparison p A) [IsDomain (A ⧸ I p A)] : IsDomain A := by
  classical
  have f : ∀ a : A, a ≠ 0 → ∃ k b, a = p ^ k * b ∧ mk (I p A) b ≠ 0 := fun a n => by
    have h : ∃ k, ¬ (p : A) ^ (k + 1) ∣ a := not_forall.1 fun d => n (eq_zero_of_all_prime_powers_dvd c.eq_zero_of_forall_pow_dvd pm fun k => (pow_dvd_pow _ k.le_succ).trans (d k))
    obtain ⟨b, e⟩ : (p : A) ^ Nat.find h ∣ a := by
      cases e : Nat.find h with
      | zero => simp
      | succ k => exact not_not.1 (Nat.find_min h (e ▸ k.lt_succ_self))
    exact ⟨_, b, e, fun z => Nat.find_spec h (by rw [pow_succ]; exact (mul_dvd_mul_left _ (period_domain_galois_compatibility.1 z)).trans e.symm.dvd)⟩
  have := (mk (I p A)).domain_nontrivial
  have : NoZeroDivisors A := ⟨fun {a b} e => by_contra fun q => by
    obtain ⟨k, a, rfl, a0⟩ := f a fun z => q (.inl z)
    obtain ⟨l, b, rfl, exi_122⟩ := f b fun z => q (.inr z)
    rw [mul_mul_mul_comm, ← pow_add, (c.1.pow _).1.mul_left_eq_zero_iff] at e
    exact mul_ne_zero a0 exi_122 (by rw [← map_mul, e, map_zero])⟩
  exact NoZeroDivisors.to_isDomain A

abbrev exists_local_analytic_test (A : Type) [CommRing A] : DualNumber A →+* A := (TrivSqZeroExt.fstHom A A A).toRingHom
theorem dual_number_adic_complete : IsAdicComplete (RingHom.ker (exists_local_analytic_test A)) (DualNumber A) := is_adic_complete_of_nilpotent (TrivSqZeroExt.kerIdeal_sq A A)
def exists_dual_coordinate_expansion {φ : R →+* A} {δ : R →+ A} (h : ArithmeticCompatibility φ δ) : R →+* DualNumber A where
  toFun s := inl (φ s) + inr (δ s)
  map_one' := by ext <;> simp [show δ 1 = 0 by simpa using h 1 1]
  map_zero' := by simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [h x y]
@[simp] theorem derivation_aeval_eq_aeval_pderiv {φ : R →+* A} {δ : R →+ A} (h : ArithmeticCompatibility φ δ) (s : R) : exists_dual_coordinate_expansion h s = inl (φ s) + inr (δ s) := rfl
theorem exists_derivation_of_section (θ : R →+* DualNumber R) (a : ∀ x, (θ x).fst = x) : ∃ d : Derivation ℤ R R, ∀ x, d x = (θ x).snd :=
  ⟨.mk' ((TrivSqZeroExt.sndHom R R).toAddMonoidHom.comp θ.toAddMonoidHom).toIntLinearMap fun x y => by simp [a, mul_comm], fun _ => rfl⟩
theorem arithmetic_compatibility_comp_derivation (φ : R →+* A) (d : Derivation ℤ R R) : ArithmeticCompatibility φ (φ.toAddMonoidHom.comp d.toAddMonoidHom) := fun a b => by simp [mul_comm]

variable {t : Fin n → R} (h : BoundedThetaHom t)
include h
theorem value_direct_sum_ge_log_card {d : Fin n → Derivation ℤ R R} (hd : IsTraceDualFrame d t) {φ : R →+* A} {δ : R →+ A} (l : ArithmeticCompatibility φ δ) (a : R) :
    δ a = ∑ j, δ (t j) * φ (d j a) := by
  let δ' : R →+ A := .mk' (fun a => ∑ j, δ (t j) * φ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  have l' : ArithmeticCompatibility φ δ' := fun a b => by
    simp [δ', mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]
  simpa [δ'] using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (hom_eq_of_congruent_lifts h dual_number_adic_complete.toIsHausdorff (g := exists_dual_coordinate_expansion l) (g' := exists_dual_coordinate_expansion l')
    (int_polynomial_hom_ext fun i => by simp [δ', hd _ _, apply_ite φ]) fun a => by simp [RingHom.mem_ker]) a)
theorem exists_trace_dual_expansion (v : Fin n → R) : ∃ d : Derivation ℤ R R, ∀ l, d (t l) = v l := by
  obtain ⟨θ, a, b⟩ := integral_of_weighted_coordinates h (exists_local_analytic_test R) TrivSqZeroExt.fst_surjective dual_number_adic_complete (ev fun l => inl (t l) + inr (v l)) (.id R) (int_polynomial_hom_ext (by simp))
  obtain ⟨d, e⟩ := exists_derivation_of_section θ a
  exact ⟨d, fun l => (e _).trans (by simpa using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun b (X l)))⟩
theorem finite_type_over_integers : Algebra.FiniteType ℤ R := RingHom.finiteType_algebraMap.1 (RingHom.ext_int ((ev t).comp (algebraMap ℤ _)) (algebraMap ℤ R) ▸
  (RingHom.FiniteType.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 h).2.2).comp
    (RingHom.finiteType_algebraMap.2 inferInstance))
theorem lifted_generator_not_evaluable : IsNoetherianRing R := have := finite_type_over_integers h; Algebra.FiniteType.isNoetherianRing ℤ R
theorem is_regular_nat_cast {q : ℕ} (z : 0 < q) : IsRegular (q : R) := map_natCast (ev t) q ▸ etale_map_regular h (.of_ne_zero (Nat.cast_ne_zero.2 z.ne'))
theorem bounded_theta_hom_iff_etale_1 (φ : R →+* A) : BoundedThetaHom (φ ∘ t) ↔ φ.Etale := by
  rw [BoundedThetaHom, ← ev, ← map_witt_eval_1]; exact ⟨presentation_support_restriction h, etale_comp_2 h⟩
theorem exists_section_derivative_matrix {d : Fin n → Derivation ℤ R R} (hd : IsTraceDualFrame d t) (τ : Fin n → R) (u : IsUnit (Matrix.of fun i j => d i (τ j))) : BoundedThetaHom τ := by
  let := (ev τ).toAlgebra
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.2 fun T _ _ J s => ?_, RingHom.FinitePresentation.of_finiteType.1
    (.of_comp_finiteType (f := algebraMap ℤ _) (RingHom.ext_int (algebraMap ℤ R) ((ev τ).comp (algebraMap ℤ _)) ▸
      RingHom.finiteType_algebraMap.2 (finite_type_over_integers h)))⟩
  have exists_unique_power_series_lift : ∀ y y' : R →+* T, (∀ f, y' f - y f ∈ J) → (fun l => y' (τ l) - y (τ l)) =
      Matrix.vecMul (fun i => y' (t i) - y (t i)) (y.mapMatrix (.of fun i l => d i (τ l))) := fun y y' m =>
    funext fun l => value_direct_sum_ge_log_card h hd (φ := y) (δ := y'.toAddMonoidHom - y.toAddMonoidHom) (fun a b => by
      have : (y' a - y a) * (y' b - y b) = 0 := s.le (sq J ▸ Ideal.mul_mem_mul (m a) (m b))
      simp; linear_combination this) (τ l)
  have k : ∀ {B : Type} [CommRing B] [Algebra (MvPolynomial (Fin n) ℤ) B] (y : R →ₐ[MvPolynomial (Fin n) ℤ] B) l,
      y (τ l) = algebraMap (MvPolynomial (Fin n) ℤ) B (X l) := fun y l =>
    (congrArg y (eval₂Hom_X' (Int.castRingHom R) τ l).symm).trans (y.commutes (X l))
  refine ⟨fun y' y e => ?_, fun x => ?_⟩
  · have m : ∀ f, y' f - y f ∈ J := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun e _)
    have := Matrix.vecMul_injective_of_isUnit (u.map (y : R →+* T).mapMatrix) ((exists_unique_power_series_lift y y' m).symm.trans
      ((funext fun l => sub_eq_zero.2 ((k y' l).trans (k y l).symm)).trans (Matrix.zero_vecMul _).symm))
    exact AlgHom.coe_ringHom_injective (hom_eq_of_congruent_lifts h (is_adic_complete_of_nilpotent s).toIsHausdorff (int_polynomial_hom_ext fun i => by simpa [sub_eq_zero] using congrFun this i) m)
  have L : ∀ v : Fin n → T, (∀ i, mk J (v i) = x (t i)) → ∃ y : R →+* T, (∀ f, mk J (y f) = x f) ∧ ∀ i, y (t i) = v i := fun v e =>
    let ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := integral_of_weighted_coordinates h (mk J) mk_surjective (J.mk_ker.symm ▸ is_adic_complete_of_nilpotent s) (ev v) x (int_polynomial_hom_ext (by simp [e]))
    ⟨y, mixed_anticommutator_eq_scaled_delta, fun i => by simpa using DFunLike.congr_fun y2 (X i)⟩
  choose v e using fun i => mk_surjective (x (t i))
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := L v e
  obtain ⟨N, hN⟩ := (u.map y.mapMatrix).exists_left_inv
  obtain ⟨y', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := L (v + Matrix.vecMul (fun l => algebraMap (MvPolynomial (Fin n) ℤ) T (X l) - y (τ l)) N) fun i =>
    (Ideal.Quotient.eq.2 (by
      rw [Pi.add_apply, add_sub_cancel_left, Matrix.vecMul, dotProduct]
      exact sum_mem fun l _ => J.mul_mem_right _ (Ideal.Quotient.eq.1 ((mixed_anticommutator_eq_scaled_delta _).trans (k x l)).symm))).trans (e i)
  have := exists_unique_power_series_lift y y' fun f => Ideal.Quotient.eq.1 ((map_zeta_ratio_inv_action f).trans (mixed_anticommutator_eq_scaled_delta f).symm)
  simp only [y2, determinant_product_equations_of_fintype, Pi.add_apply, add_sub_cancel_left, Matrix.vecMul_vecMul, hN, Matrix.vecMul_one] at this
  exact ⟨⟨y', DFunLike.congr_fun (int_polynomial_hom_ext (g := y'.comp (ev τ)) fun l => by simpa using congrFun this l)⟩, AlgHom.ext map_zeta_ratio_inv_action⟩
omit h

theorem aev_100 : coordinate_ratio_analyticity_and_matrix_ode := fun _ _ _ t h => ⟨Classical.skolem.1 fun i => exists_trace_dual_expansion h _, fun d hd => ⟨fun i j a => by
  simpa [LieRing.of_associative_ring_bracket, hd _ _, apply_ite (d _), sub_eq_zero] using value_direct_sum_ge_log_card h hd (arithmetic_compatibility_comp_derivation (.id _) ⁅d i, d j⁆) a,
  fun _ _ _ _ => value_direct_sum_ge_log_card h hd⟩⟩
theorem etale_reduction_of_etale_coordinates : specialization_differential_valuation := fun _ _ _ t h => ⟨lifted_generator_not_evaluable h, finite_type_over_integers h, fun _ => is_regular_nat_cast h, fun A _ φ => ⟨bounded_theta_hom_iff_etale_1 h φ, fun q e ⟨_, _, _⟩ ⟨_, _, _⟩ r d =>
  by_contra fun z => (etale_map_regular (split_invariant_frame_iff_etale.1 (etale_specialization_of_relations e)) (.of_ne_zero (mt period_domain_galois_compatibility.1 z))).ne_zero (period_domain_galois_compatibility.2 d)⟩, fun _ => ⟨isi_100 h, fun _ τ hd => exists_section_derivative_matrix h hd τ⟩⟩
theorem integral_ring_principle : valuation_derivative_bound_1 := by
  intro S R R' _ _ _ ψ ψ'
  algebraize [ψ, ψ']
  have U : ∀ (A : Type) [CommRing A] (ξ : R →+* A) (coordinate_values : R' →+* A), ξ.comp ψ = coordinate_values.comp ψ' → ∃ ζ : R ⊗[S] R' →+* A,
      ζ.comp (algebraMap R _) = ξ ∧ ζ.comp Algebra.TensorProduct.includeRight.toRingHom = coordinate_values := fun A _ ξ coordinate_values e =>
    let := (ξ.comp ψ).toAlgebra
    ⟨(Algebra.TensorProduct.productMap (⟨ξ, fun _ => rfl⟩ : R →ₐ[S] A) ⟨coordinate_values, fun r => (DFunLike.congr_fun e r).symm⟩).toRingHom,
      by ext; simp, by ext; simp⟩
  have c : (algebraMap R (R ⊗[S] R')).comp ψ = Algebra.TensorProduct.includeRight.toRingHom.comp ψ' :=
    RingHom.ext fun r => (Algebra.TensorProduct.includeRight.commutes r).symm
  refine ⟨R ⊗[S] R', inferInstance, _, _, c, eq_top_iff.2 fun x m => ?_,
    fun e => have : Algebra.Etale S R' := e; RingHom.etale_algebraMap.2 inferInstance,
    fun e => have : Module.Finite S R' := e; RingHom.finite_algebraMap.2 inferInstance, U, fun δ δ' l l' e => ?_⟩
  · clear m
    induction x with
    | add x y a b => exact add_mem a b
    | tmul a b =>
      rw [show a ⊗ₜ[S] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) by simp]
      exact mul_mem (SetLike.le_def.1 le_sup_left ⟨a, rfl⟩) (SetLike.le_def.1 le_sup_right ⟨b, rfl⟩)
  obtain ⟨θ, a, b⟩ := U _ (exists_dual_coordinate_expansion l) (exists_dual_coordinate_expansion l') (RingHom.ext fun s => congrArg₂ (inl · + inr ·) (DFunLike.congr_fun c s) (e s))
  obtain ⟨d, e⟩ := exists_derivation_of_section θ (DFunLike.congr_fun (Algebra.TensorProduct.ringHom_ext (f := (exists_local_analytic_test _).comp θ) (g := .id _)
    (RingHom.ext fun r => (congrArg (exists_local_analytic_test _) (DFunLike.congr_fun a r)).trans (by simp))
    (RingHom.ext fun r => (congrArg (exists_local_analytic_test _) (DFunLike.congr_fun b r)).trans (by simp))))
  exact ⟨d, fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun a r)).trans (by simp)),
    fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun b r)).trans (by simp))⟩
theorem aeval_eq_zero_iff_linear_tests {ι : R →+* S} : val_166 p ι ↔ BoundedMatrixComparison p S ∧ OrderedFamilyIso p ι := by
  simp only [val_166, BoundedMatrixComparison, OrderedFamilyIso, and_assoc, ← sub_eq_iff_eq_add']; rfl
theorem quotient_domain_of_ordered_iso {ι : R →+* S} (i : OrderedFamilyIso p ι) [IsDomain (R ⧸ I p R)] : IsDomain (S ⧸ I p S) :=
  (RingEquiv.ofBijective _ (mapped_relation_iff_coeff_eq_zero.1 i)).symm.toMulEquiv.isDomain _
theorem tendsto_of_completion_fixed : modular_matrix_condition_9 := fun p n R _ t hp ⟨h, _, _⟩ => by
  refine ⟨by simpa only [aeval_eq_zero_iff_linear_tests] using period_coordinate_list.E.tendsto_of_completion_fixed (is_regular_nat_cast h hp.pos), fun S _ ι c => ?_⟩
  obtain ⟨c, i⟩ := aeval_eq_zero_iff_linear_tests.1 c
  have := quotient_domain_of_ordered_iso i
  have := lifted_generator_not_evaluable h
  refine ⟨(injective_iff_map_eq_zero _).2 fun a e => eq_zero_of_all_prime_powers_dvd (.of_isDomain _ (Ideal.Quotient.nontrivial_iff.1 inferInstance)) pm fun k =>
    pow_dvd_of_map_pow_dvd_1 c.1 i.2 k a (e ▸ dvd_zero _), prime_quotient_substitution_relations c, mapped_relation_iff_coeff_eq_zero.1 i,
    ⟨_, etale_comp_2 (.of_bijective (MvPolynomial.mapEquiv (Fin n) (Int.quotientSpanNatEquivZMod p).symm).bijective)
      (split_invariant_frame_iff_etale_1.1 (show SplitInvariantFrame p (ev (ι ∘ t)) from map_witt_eval_1 ι t ▸ (etale_specialization_of_relations h).comp i.exists_unique_adic_variable_lift)),
      fun l => (congrArg _ (MvPolynomial.map_X _ l)).trans (eval₂Hom_X' _ _ l)⟩,
    fun A _ f a => exists_countable_compatible_extension c.1 i a pm f, fun d => ?_, fun A _ δ a e => AddMonoidHom.ext (exists_computable_phase_bound i.1 a pm δ e)⟩
  obtain ⟨θ, a, -⟩ := exists_countable_compatible_extension c.1 i (derivation_power_series_map_add (B := DualNumber S) (LinearEquiv.finTwoArrow S S).symm.toAddEquiv c.2) pm (exists_dual_coordinate_expansion (arithmetic_compatibility_comp_derivation ι d))
  obtain ⟨d', e⟩ := exists_derivation_of_section θ (DFunLike.congr_fun (ring_hom_ext_of_surjective_mod i.1 c.eq_zero_of_forall_pow_dvd pm (g := (exists_local_analytic_test S).comp θ) (g' := .id S)
    (RingHom.ext fun r => (congrArg (exists_local_analytic_test _) (DFunLike.congr_fun a r)).trans (by simp))))
  exact ⟨d', fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun a r)).trans (by simp))⟩

end finite_scale_index.extended_lie_algebra.R
