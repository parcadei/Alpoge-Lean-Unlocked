import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafPullbackEqComap_M66304
import R.PullbackChart_M53536
import R.CompAppTopApply_M28711
import R.BlowupChartCoordinateApply_M68617
import R.ExceptionalChartVariable_M33954
import R.RestrictCoordinateIdeal_M86799
import R.EtaleCoordinateChart_M97060
import R.CoordinateIdealSpanRestriction_M33473
import R.IdealBoundaryOfSmoothCenter_M97966
import R.MemOrderAtLeastLocus_M29553
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem closure_maximal_irreducible {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : closure C = C :=
  hmax (closure C) hC.closure (hS.closure_subset_iff.mpr hCS) subset_closure

theorem is_closed_maximal_irreducible {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : IsClosed C := by
  have h1 : IsIrreducible (closure C) := hC.closure
  have h2 : closure C ⊆ S := hS.closure_subset_iff.mpr hCS
  have h3 : C ⊆ closure C := subset_closure
  have h : closure C = C := hmax (closure C) h1 h2 h3
  exact closure_eq_iff_isClosed.mp h

theorem exists_generic_point_maximal_irreducible {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : ∃ ξ : X, closure ({ξ} : Set X) = C := by
  have h_loc_16356 : IsClosed C := is_closed_maximal_irreducible hC hCS hmax hS
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC h_loc_16356
  exact ⟨ξ, hξ⟩

theorem generic_point_mem_open {X : Scheme.{u}} {C S : Set X}
    (_hC : IsIrreducible C) (h_arg_12953 : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) {ξ coordinate_values : X} (hξ : closure ({ξ} : Set X) = C) (h_loc_11991 : coordinate_values ∈ S)
    (hspec : ξ ∈ closure ({coordinate_values} : Set X)) : coordinate_values = ξ := by
  have hirr : IsIrreducible (closure ({coordinate_values} : Set X)) :=
    (isIrreducible_singleton (x := coordinate_values)).closure
  have hsub : closure ({coordinate_values} : Set X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_loc_11991)
  have h_subset_78 : C ⊆ closure ({coordinate_values} : Set X) := by
    rw [← hξ]
    exact closure_minimal (Set.singleton_subset_iff.mpr hspec) isClosed_closure
  have heq : closure ({coordinate_values} : Set X) = C := hmax _ hirr hsub h_subset_78
  have nonvanishing_on_closed_ball_of_frequently : closure ({coordinate_values} : Set X) = closure ({ξ} : Set X) := by rw [heq, hξ]
  exact (inseparable_iff_closure_eq.mpr nonvanishing_on_closed_ball_of_frequently).eq

def total_multiplicity {T : Type*} (f : T →₀ ℕ) : ℕ := f.sum fun _ n => n

theorem total_multiplicity_zero {T : Type*} : total_multiplicity (0 : T →₀ ℕ) = 0 := by
  simp [total_multiplicity]

theorem total_multiplicity_add {T : Type*} (f g : T →₀ ℕ) : total_multiplicity (f + g) = total_multiplicity f + total_multiplicity g := by
  show (f + g).sum (fun _ n => n) = f.sum (fun _ n => n) + g.sum (fun _ n => n)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem total_multiplicity_single {T : Type*} [DecidableEq T] (t : T) (n : ℕ) :
    total_multiplicity (Finsupp.single t n) = n := by
  show (Finsupp.single t n).sum (fun _ m => m) = n
  exact Finsupp.sum_single_index rfl

def eval_monomial_1 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f : T →₀ ℕ) : A :=
  f.prod fun t n => x t ^ n

theorem monomial_eval_zero_1 {A : Type*} [CommRing A] {T : Type*} (x : T → A) :
    eval_monomial_1 x (0 : T →₀ ℕ) = 1 := by
  simp [eval_monomial_1]

theorem monomial_eval_add_1 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f g : T →₀ ℕ) :
    eval_monomial_1 x (f + g) = eval_monomial_1 x f * eval_monomial_1 x g := by
  show (f + g).prod (fun t n => x t ^ n)
      = f.prod (fun t n => x t ^ n) * g.prod (fun t n => x t ^ n)
  exact Finsupp.prod_add_index' (fun a => pow_zero (x a)) (fun a b₁ b₂ => pow_add (x a) b₁ b₂)

theorem monomial_eval_single {A : Type*} [CommRing A] {T : Type*} [DecidableEq T] (x : T → A)
    (t : T) (n : ℕ) : eval_monomial_1 x (Finsupp.single t n) = x t ^ n := by
  show (Finsupp.single t n).prod (fun t m => x t ^ m) = x t ^ n
  exact Finsupp.prod_single_index (pow_zero (x t))

theorem map_monomial_eval {A B : Type*} [CommRing A] [CommRing B] {T : Type*} (φ : A →+* B)
    (x : T → A) (f : T →₀ ℕ) : φ (eval_monomial_1 x f) = eval_monomial_1 (fun t => φ (x t)) f := by
  classical
  simp [eval_monomial_1, Finsupp.prod, map_prod, map_pow]

private theorem prod_pow_mem_ideal_pow {A : Type*} [CommRing A] {T : Type*}
    (x : T → A) (I : Ideal A) (hx : ∀ t : T, x t ∈ I) (g : T → ℕ) (s : Finset T) :
    (∏ t ∈ s, x t ^ g t) ∈ I ^ (∑ t ∈ s, g t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx a) (g a)) ih

theorem monomial_mem_ideal_pow {A : Type*} [CommRing A] {T : Type*} (x : T → A) (I : Ideal A)
    (hx : ∀ t : T, x t ∈ I) (f : T →₀ ℕ) : eval_monomial_1 x f ∈ I ^ total_multiplicity f := by
  have h1 : eval_monomial_1 x f = ∏ t ∈ f.support, x t ^ f t := rfl
  have h2 : total_multiplicity f = ∑ t ∈ f.support, f t := rfl
  rw [h1, h2]
  exact prod_pow_mem_ideal_pow x I hx (fun t => f t) f.support

def erased_monomial_eval {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) : A :=
  x s ^ (c - total_multiplicity f) * eval_monomial_1 (fun t : ↥(S.erase s) => x t.1) f

private theorem map_monomial_common_factor {A B : Type*} [CommRing A] [CommRing B]
    {T : Type*} (φ : A →+* B) (u : T → A) (v : T → B) (b : B)
    (h : ∀ t : T, φ (u t) = v t * b) (f : T →₀ ℕ) :
    φ (eval_monomial_1 u f) = eval_monomial_1 v f * b ^ total_multiplicity f := by
  classical
  refine Finsupp.induction_linear f ?_ ?_ ?_
  · simp only [monomial_eval_zero_1, total_multiplicity_zero, pow_zero, mul_one, map_one]
  · intro p q hp hq
    simp only [monomial_eval_add_1, total_multiplicity_add, map_mul, hp, hq, pow_add]
    ring
  · intro t n
    simp only [monomial_eval_single, total_multiplicity_single, map_pow, h, mul_pow]

theorem map_erased_monomial {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {m : ℕ}
    (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m)
    (h_surj_15 : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : total_multiplicity f ≤ c) :
    φ (erased_monomial_eval x S s c f) =
      y s ^ c * eval_monomial_1 (fun t : ↥(S.erase s) => y t.1) f := by
  have h_loc_24996 : ∀ t : ↥(S.erase s), φ (x t.1) = y t.1 * y s := by
    intro t
    obtain ⟨polynomial_criterion_of_level_bounds, htS⟩ := Finset.mem_erase.mp t.2
    exact hφ t.1 htS polynomial_criterion_of_level_bounds
  have h_monic_17 : erased_monomial_eval x S s c f
      = x s ^ (c - total_multiplicity f) * eval_monomial_1 (fun t : ↥(S.erase s) => x t.1) f := rfl
  have key := map_monomial_common_factor φ (fun t : ↥(S.erase s) => x t.1)
      (fun t : ↥(S.erase s) => y t.1) (y s) h_loc_24996 f
  rw [h_monic_17, map_mul, map_pow, h_surj_15, key]
  have hc : y s ^ c = y s ^ (c - total_multiplicity f) * y s ^ total_multiplicity f := by
    rw [← pow_add, Nat.sub_add_cancel hf]
  rw [hc]
  ring

def coordinate_transform_ideal {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) : Ideal A :=
  Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, total_multiplicity f ≤ c ∧ a = erased_monomial_eval x S s c f}

private theorem erased_monomial_span {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) :
    coordinate_transform_ideal x S s c =
      Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, total_multiplicity f ≤ c ∧
        a = erased_monomial_eval x S s c f} := rfl

private theorem erased_monomial_eval_mem {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ)
    (hf : total_multiplicity f ≤ c) :
    erased_monomial_eval x S s c f ∈ coordinate_transform_ideal x S s c := by
  rw [erased_monomial_span x S s c]
  exact Ideal.subset_span ⟨f, hf, rfl⟩

private theorem erased_monomial_mul_pivot {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : total_multiplicity f ≤ c) :
    erased_monomial_eval x S s c f * x s ∈ coordinate_transform_ideal x S s (c + 1) := by
  have h1 : c + 1 - total_multiplicity f = (c - total_multiplicity f) + 1 := by omega
  have h2 : erased_monomial_eval x S s c f * x s = erased_monomial_eval x S s (c + 1) f := by
    simp only [erased_monomial_eval, h1, pow_succ]
    ring
  rw [h2]
  exact erased_monomial_eval_mem x S s (c + 1) f (hf.trans (Nat.le_succ c))

private theorem erased_monomial_mul_other {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : total_multiplicity f ≤ c)
    (t : ↥(S.erase s)) :
    erased_monomial_eval x S s c f * x t.1 ∈ coordinate_transform_ideal x S s (c + 1) := by
  have exists_weighted_homogeneous_monic_relation : total_multiplicity (f + Finsupp.single t 1) = total_multiplicity f + 1 := by
    rw [total_multiplicity_add, total_multiplicity_single]
  have h3 : c + 1 - (total_multiplicity f + 1) = c - total_multiplicity f := by omega
  have h2 : erased_monomial_eval x S s c f * x t.1
      = erased_monomial_eval x S s (c + 1) (f + Finsupp.single t 1) := by
    simp only [erased_monomial_eval, exists_weighted_homogeneous_monic_relation, h3, monomial_eval_add_1, monomial_eval_single, pow_one]
    ring
  rw [h2]
  refine erased_monomial_eval_mem x S s (c + 1) (f + Finsupp.single t 1) ?_
  rw [exists_weighted_homogeneous_monic_relation]
  omega

private theorem mul_coordinate_mem_succ {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (i : Fin m) (hi : i ∈ S) (r : A)
    (hr : r ∈ coordinate_transform_ideal x S s c) :
    r * x i ∈ coordinate_transform_ideal x S s (c + 1) := by
  have key : coordinate_transform_ideal x S s c ≤
      Submodule.comap (LinearMap.mulRight A (x i)) (coordinate_transform_ideal x S s (c + 1)) := by
    rw [erased_monomial_span x S s c]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨f, hf, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    by_cases his : i = s
    · have hx : erased_monomial_eval x S s c f * x i = erased_monomial_eval x S s c f * x s := by rw [his]
      rw [hx]
      exact erased_monomial_mul_pivot x S s c f hf
    · exact erased_monomial_mul_other x S s c f hf ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩
  have h := key hr
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  exact h

private theorem mul_span_mem_succ {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (r : A) (hr : r ∈ coordinate_transform_ideal x S s c)
    (y : A) (hy : y ∈ Ideal.span (x '' (S : Set (Fin m)))) :
    r * y ∈ coordinate_transform_ideal x S s (c + 1) := by
  have key : Ideal.span (x '' (S : Set (Fin m))) ≤
      Submodule.comap (LinearMap.mulRight A r) (coordinate_transform_ideal x S s (c + 1)) := by
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    rw [mul_comm (x i) r]
    exact mul_coordinate_mem_succ x S s c i (Finset.mem_coe.mp hi) r hr
  have h := key hy
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  rw [mul_comm r y]
  exact h

theorem span_pow_le_monomial_ideal {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (_hs : s ∈ S) (c : ℕ) :
    Ideal.span (x '' (S : Set (Fin m))) ^ c ≤ coordinate_transform_ideal x S s c := by
  induction c with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      have h0 : (1 : A) = erased_monomial_eval x S s 0 0 := by
        simp [erased_monomial_eval, total_multiplicity_zero, monomial_eval_zero_1]
      rw [h0]
      exact erased_monomial_eval_mem x S s 0 0 total_multiplicity_zero.le
  | succ c ih =>
      rw [pow_succ]
      refine Ideal.mul_le.mpr ?_
      intro r hr y hy
      exact mul_span_mem_succ x S s c r (ih hr) y hy

private theorem map_constant_eq_ker_quotient {R : Type*} [CommRing R] (P : Ideal R)
    (σ : Type*) :
    Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P =
      RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) := by
  rw [MvPolynomial.ker_map, Ideal.mk_ker]

theorem prime_map_constant {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (σ : Type*) :
    (Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P).IsPrime := by
  have hdom : IsDomain (R ⧸ P) := inferInstance
  have h_loc_3374 : IsDomain (MvPolynomial σ (R ⧸ P)) := inferInstance
  rw [map_constant_eq_ker_quotient P σ]
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro hmem
    have h1 : (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) 1 = 0 := RingHom.mem_ker.mp hmem
    rw [map_one] at h1
    have h2 := congrArg (fun f : MvPolynomial σ (R ⧸ P) => MvPolynomial.constantCoeff f) h1
    simp only [map_one, map_zero] at h2
    exact one_ne_zero h2
  · intro x y hxy
    rw [RingHom.mem_ker, map_mul] at hxy
    rcases mul_eq_zero.mp hxy with h | h
    · exact Or.inl (RingHom.mem_ker.mpr h)
    · exact Or.inr (RingHom.mem_ker.mpr h)

private theorem monomial_mem_of_polynomial_mem {R : Type*} [CommRing R] {σ : Type*}
    (subset_polynomial : Ideal (MvPolynomial σ R)) [subset_polynomial.IsPrime]
    (stable_subspace_of_commuting_span : ∀ K : Ideal (MvPolynomial σ R), K.IsPrime → K ≤ subset_polynomial → subset_polynomial ≤ K)
    {p : MvPolynomial σ R} (hp : p ∈ subset_polynomial) (d : σ →₀ ℕ) :
    MvPolynomial.C (p.coeff d) ∈ subset_polynomial := by
  have hq : (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) subset_polynomial).IsPrime :=
    Ideal.comap_isPrime (MvPolynomial.C : R →+* MvPolynomial σ R) subset_polynomial
  have hle : Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R)
      (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) subset_polynomial) ≤ subset_polynomial :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have has_independent_restrictions := stable_subspace_of_commuting_span _
    (prime_map_constant (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) subset_polynomial) σ) hle
  exact Ideal.mem_comap.mp ((MvPolynomial.mem_map_C_iff.mp (has_independent_restrictions hp)) d)

private theorem constant_mul_variables_eq_monomial {R : Type*} [CommRing R] {σ : Type*}
    (f : σ →₀ ℕ) (r : R) :
    MvPolynomial.C r * eval_monomial_1 (fun t : σ => (MvPolynomial.X t : MvPolynomial σ R)) f
      = MvPolynomial.monomial f r :=
  MvPolynomial.monomial_eq.symm

theorem coordinate_transform_factorization {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {m : ℕ} (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S)
    (h_surj_15 : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (hy : y s ∈ nonZeroDivisors B)
    (e : (B ⧸ Ideal.span {y s}) ≃+*
      MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
    (heC : ∀ a : A, e (Ideal.Quotient.mk (Ideal.span {y s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a))
    (heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {y s}) (y t.1)) = MvPolynomial.X t)
    (P : Ideal B) [P.IsPrime] (h_loc_22316 : y s ∈ P)
    (h_loc_2095 : ∀ Q : Ideal B, Q.IsPrime → Q ≤ P → y s ∈ Q → P ≤ Q)
    (c : ℕ) (J : Ideal A) (blo_104 : J ≤ Ideal.span (x '' (S : Set (Fin m))) ^ c)
    (J' : Ideal B) (h_le_2850 : J' ≤ P)
    (is_unit_of_matrix_base_change : Ideal.map φ J ≤ Ideal.span {y s ^ c} * J') :
    J ≤ Ideal.comap φ P ^ (c + 1) := by
  classical
  obtain ⟨Ψ, h_arg_6832, hΨ⟩ :
      ∃ Ψ : B →+* MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))),
        Function.Surjective Ψ ∧
          ∀ b : B, Ψ b = e (Ideal.Quotient.mk (Ideal.span {y s}) b) := by
    refine ⟨e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {y s})), ?_, ?_⟩
    · intro q
      obtain ⟨z, hz⟩ := e.surjective q
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨b, ?_⟩
      show e (Ideal.Quotient.mk (Ideal.span {y s}) b) = q
      rw [hb, hz]
    · intro b
      simp
  have h_loc_9102 : Ψ (y s) = 0 := by
    rw [hΨ, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (y s)), map_zero]
  have h_loc_20219 : ∀ a : A, Ψ (φ a)
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a) := by
    intro a
    rw [hΨ]
    exact heC a
  have h_loc_14330 : ∀ t : ↥(S.erase s), Ψ (y t.1) = MvPolynomial.X t := by
    intro t
    rw [hΨ]
    exact heX t
  have h_loc_24996 : (fun t : ↥(S.erase s) => Ψ (y t.1))
      = fun t : ↥(S.erase s) => (MvPolynomial.X t :
        MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m))))) := funext h_loc_14330
  have h_loc_11069 : RingHom.ker Ψ ≤ P := by
    intro b hb
    have analytic_polynomial_condition_of_special_linear : Ψ b = 0 := RingHom.mem_ker.mp hb
    rw [hΨ] at analytic_polynomial_condition_of_special_linear
    have hb1 : (Ideal.Quotient.mk (Ideal.span {y s})) b = 0 := by
      apply e.injective
      rw [analytic_polynomial_condition_of_special_linear, map_zero]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h_loc_22316)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb1)
  have h_le_5951 : Ideal.comap Ψ (Ideal.map Ψ P) ≤ P := by
    intro b hb
    obtain ⟨p0, h_loc_7802, h_arg_7483⟩ :=
      (Ideal.mem_map_iff_of_surjective Ψ h_arg_6832).mp (Ideal.mem_comap.mp hb)
    have residue_matrix_finset_property : b - p0 ∈ RingHom.ker Ψ := by
      rw [RingHom.mem_ker, map_sub, h_arg_7483, sub_self]
    have h_loc_4651 : (b - p0) + p0 ∈ P := P.add_mem (h_loc_11069 residue_matrix_finset_property) h_loc_7802
    simpa using h_loc_4651
  have hPprime : (Ideal.map Ψ P).IsPrime := by
    constructor
    · intro htop
      have h1 : (1 : MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
          ∈ Ideal.map Ψ P := by
        rw [htop]
        exact Submodule.mem_top
      have h2 : (1 : B) ∈ Ideal.comap Ψ (Ideal.map Ψ P) := by
        rw [Ideal.mem_comap, map_one]
        exact h1
      have h_ne_181 : P = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        exact h_le_5951 h2
      exact Ideal.IsPrime.ne_top ‹P.IsPrime› h_ne_181
    · intro p q hpq
      obtain ⟨b, rfl⟩ := h_arg_6832 p
      obtain ⟨b', rfl⟩ := h_arg_6832 q
      have hb : b * b' ∈ P := by
        apply h_le_5951
        rw [Ideal.mem_comap, map_mul]
        exact hpq
      rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hb with h | h
      · exact Or.inl (Ideal.mem_map_of_mem Ψ h)
      · exact Or.inr (Ideal.mem_map_of_mem Ψ h)
  have stable_subspace_of_commuting_span : ∀ K : Ideal (MvPolynomial ↥(S.erase s)
      (A ⧸ Ideal.span (x '' (S : Set (Fin m))))),
      K.IsPrime → K ≤ Ideal.map Ψ P → Ideal.map Ψ P ≤ K := by
    intro K hK hle
    have := hK
    have h2 : Ideal.comap Ψ K ≤ P := le_trans (Ideal.comap_mono hle) h_le_5951
    have h3 : y s ∈ Ideal.comap Ψ K := by
      rw [Ideal.mem_comap, h_loc_9102]
      exact K.zero_mem
    have h4 := h_loc_2095 (Ideal.comap Ψ K) (Ideal.comap_isPrime Ψ K) h2 h3
    exact le_trans (Ideal.map_mono h4) (Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hxQ : ∀ i ∈ S, x i ∈ Ideal.comap φ P := by
    intro i hi
    rw [Ideal.mem_comap]
    by_cases h : i = s
    · rw [h, h_surj_15]
      exact h_loc_22316
    · rw [hφ i hi h]
      exact Ideal.mul_mem_left _ _ h_loc_22316
  have h_monic_39 : ∀ f : ↥(S.erase s) →₀ ℕ, total_multiplicity f ≤ c →
      erased_monomial_eval x S s c f ∈ Ideal.comap φ P ^ c := by
    intro f hf
    have h1 : x s ^ (c - total_multiplicity f) ∈ Ideal.comap φ P ^ (c - total_multiplicity f) :=
      Ideal.pow_mem_pow (hxQ s hs) _
    have h2 : eval_monomial_1 (fun t : ↥(S.erase s) => x t.1) f ∈ Ideal.comap φ P ^ total_multiplicity f :=
      monomial_mem_ideal_pow (fun t : ↥(S.erase s) => x t.1) (Ideal.comap φ P)
        (fun t => hxQ t.1 (Finset.mem_of_mem_erase t.2)) f
    have h3 := Ideal.mul_mem_mul h1 h2
    rw [← pow_add, Nat.sub_add_cancel hf] at h3
    exact h3
  intro a ha
  have haM : a ∈ coordinate_transform_ideal x S s c :=
    span_pow_le_monomial_ideal x S s hs c (blo_104 ha)
  have h_mem_1772 : a ∈ Submodule.span A
      {b : A | ∃ f : ↥(S.erase s) →₀ ℕ, total_multiplicity f ≤ c ∧ b = erased_monomial_eval x S s c f} := haM
  obtain ⟨cf, h_arg_2948, h_arg_11394⟩ := Submodule.mem_span_set.mp h_mem_1772
  have hex : ∀ g ∈ cf.support, ∃ f : ↥(S.erase s) →₀ ℕ,
      total_multiplicity f ≤ c ∧ g = erased_monomial_eval x S s c f := by
    intro g hg
    exact h_arg_2948 (Finset.mem_coe.mpr hg)
  choose! h_arg_6478 h_loc_13924 hfeq using hex
  have hinj : ∀ g ∈ cf.support, ∀ g' ∈ cf.support, h_arg_6478 g = h_arg_6478 g' → g = g' := by
    intro g hg g' hg' hgg
    have e1 := hfeq g hg
    rw [hgg] at e1
    exact e1.trans (hfeq g' hg').symm
  have hsum : a = ∑ i ∈ cf.support, cf i * i := by
    rw [← h_arg_11394]
    simp [Finsupp.sum, smul_eq_mul]
  have ha' : a = ∑ i ∈ cf.support, cf i * erased_monomial_eval x S s c (h_arg_6478 i) := by
    rw [hsum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← hfeq i hi]
  have hφa : φ a = y s ^ c *
      ∑ i ∈ cf.support, φ (cf i) * eval_monomial_1 (fun t : ↥(S.erase s) => y t.1) (h_arg_6478 i) := by
    rw [ha', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [map_mul, map_erased_monomial φ x y S s h_surj_15 hφ c (h_arg_6478 i) (h_loc_13924 i hi)]
    ring
  have h_mem_468 : φ a ∈ Ideal.span {y s ^ c} * J' := is_unit_of_matrix_base_change (Ideal.mem_map_of_mem φ ha)
  obtain ⟨j, h_arg_271, h_loc_21485⟩ := Ideal.mem_span_singleton_mul.mp h_mem_468
  have h_mem_1662 : (∑ i ∈ cf.support, φ (cf i) *
      eval_monomial_1 (fun t : ↥(S.erase s) => y t.1) (h_arg_6478 i)) = j := by
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hy c)).mp ?_
    rw [← hφa]
    exact h_loc_21485.symm
  have h_mem_1873 : (∑ i ∈ cf.support, φ (cf i) *
      eval_monomial_1 (fun t : ↥(S.erase s) => y t.1) (h_arg_6478 i)) ∈ P := by
    rw [h_mem_1662]
    exact h_le_2850 h_arg_271
  have h_mem_709 : Ψ (∑ i ∈ cf.support, φ (cf i) *
        eval_monomial_1 (fun t : ↥(S.erase s) => y t.1) (h_arg_6478 i))
      = ∑ i ∈ cf.support, MvPolynomial.monomial (h_arg_6478 i)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_mul, h_loc_20219, map_monomial_eval, h_loc_24996]
    exact constant_mul_variables_eq_monomial (h_arg_6478 i) _
  have hcoeff : ∀ g₀ ∈ cf.support,
      (∑ i ∈ cf.support, MvPolynomial.monomial (h_arg_6478 i)
            (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i))).coeff (h_arg_6478 g₀)
        = Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g₀) := by
    intro g₀ hg₀
    have exists_square_parameter_configuration : ∀ g ∈ cf.support, g ≠ g₀ →
        (MvPolynomial.monomial (h_arg_6478 g)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g))).coeff (h_arg_6478 g₀) = 0 := by
      intro g hg eva_108
      have hne' : h_arg_6478 g ≠ h_arg_6478 g₀ := fun hh => eva_108 (hinj g hg g₀ hg₀ hh)
      rw [MvPolynomial.coeff_monomial, if_neg hne']
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem g₀ hg₀ exists_square_parameter_configuration,
      MvPolynomial.coeff_monomial]
    simp
  have h_mem_1881 : ∀ g ∈ cf.support, cf g ∈ Ideal.comap φ P := by
    intro g hg
    have h1 : Ψ (∑ i ∈ cf.support, φ (cf i) *
        eval_monomial_1 (fun t : ↥(S.erase s) => y t.1) (h_arg_6478 i)) ∈ Ideal.map Ψ P :=
      Ideal.mem_map_of_mem Ψ h_mem_1873
    rw [h_mem_709] at h1
    have h2 := monomial_mem_of_polynomial_mem (Ideal.map Ψ P) stable_subspace_of_commuting_span h1 (h_arg_6478 g)
    rw [hcoeff g hg] at h2
    have h3 : Ψ (φ (cf g)) ∈ Ideal.map Ψ P := by
      rw [h_loc_20219]
      exact h2
    exact Ideal.mem_comap.mpr (h_le_5951 (Ideal.mem_comap.mpr h3))
  rw [ha']
  refine Ideal.sum_mem _ ?_
  intro i hi
  have h3 : (Ideal.comap φ P) ^ (c + 1)
      = (Ideal.comap φ P) * (Ideal.comap φ P) ^ c := by
    rw [pow_succ, mul_comm]
  rw [h3]
  exact Ideal.mul_mem_mul (h_mem_1881 i hi) (h_monic_39 (h_arg_6478 i) (h_loc_13924 i hi))

private theorem map_point_prime_le_maximal_ideal {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) :
    Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (hU.primeIdealOf x).asIdeal
      ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) := by
  have := hU.isLocalization_stalk x
  refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  rw [Ideal.mem_comap]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (hU.primeIdealOf x).asIdeal a).mpr ha

private theorem mem_support_iff_ideal_le_prime {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) (x : ↥U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  constructor
  · intro hx
    exact ideal_le_prime_of_mem_support I hU x.2 hx
  · intro hx
    rw [mem_support_iff_stalk_le_maximal_ideal, stalk_ideal_eq_map_germ I (x : X) ⟨U, hU⟩ x.2]
    exact le_trans (Ideal.map_mono hx) (map_point_prime_le_maximal_ideal hU x)

private theorem le_order_of_ideal_le_prime_pow {X : Scheme.{u}} (J : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) (n : ℕ)
    (h : J.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal ^ n) :
    ((n : ℕ) : ℕ∞) ≤ ideal_order_at J (x : X) := by
  rw [stalk_le_maximal_ideal_pow, stalk_ideal_eq_map_germ J (x : X) ⟨U, hU⟩ x.2]
  calc Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (J.ideal ⟨U, hU⟩)
      ≤ Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          ((hU.primeIdealOf x).asIdeal ^ n) := Ideal.map_mono h
    _ = (Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          (hU.primeIdealOf x).asIdeal) ^ n := Ideal.map_pow _ _ _
    _ ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) ^ n :=
        Ideal.pow_right_mono (map_point_prime_le_maximal_ideal hU x) n

private theorem prime_ideal_of_surjective {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (q : PrimeSpectrum Γ(X, U)) :
    ∃ y : ↥U, hU.primeIdealOf y = q := by
  refine ⟨hU.isoSpec.inv.base q, ?_⟩
  have h0 := congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) => f.base q) hU.isoSpec.inv_hom_id
  exact h0

theorem transform_boundary_condition_1 {k : Type u} [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [IsLocallyNoetherian X] [IsLocallyNoetherian X₁]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hE : boundary_resolution_condition p Z E)
    (π : X₁ ⟶ X) (hπ : ideal_morphism_condition π Z)
    (J : X.IdealSheafData) (c : ℕ)
    (h_loc_11950 : ∀ x : X, x ∈ Z.support → ideal_order_at J x = (c : ℕ∞))
    (J' : X₁.IdealSheafData)
    (trace_bound_of_entry_bounds : pullback_ideal_sheaf π Z ^ c * J' = J.comap π)
    (C : Set X₁)
    (h_loc_18062 : IsIrreducible C)
    (h_subset_78 : C ⊆ ((pullback_ideal_sheaf π Z).support : Set X₁))
    (h_le_3171 : ∀ T : Set X₁, IsIrreducible T →
      T ⊆ ((pullback_ideal_sheaf π Z).support : Set X₁) → C ⊆ T → T = C) :
    ¬ (C ⊆ (J'.support : Set X₁)) := by
  classical
  intro h_arg_1515
  have h_loc_6603 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smooth_of_boundary_resolution Z E hE
  have hclosed : IsClosed ((pullback_ideal_sheaf π Z).support : Set X₁) :=
    (pullback_ideal_sheaf π Z).support.2
  obtain ⟨ξ, hξ⟩ := exists_generic_point_maximal_irreducible h_loc_18062 h_subset_78 h_le_3171 hclosed
  have h_mem_934 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure rfl
  have h_mem_2080 : ξ ∈ (pullback_ideal_sheaf π Z).support := h_subset_78 h_mem_934
  have h_loc_18796 : ξ ∈ J'.support := h_arg_1515 h_mem_934
  have h_loc_568 : π.base ξ ∈ Z.support := by
    have h1 : ξ ∈ (Z.comap π).support := by
      rw [← ideal_sheaf_pullback_eq_comap π Z]; exact h_mem_2080
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    exact h1
  obtain ⟨U, hU, m, cc, S, h_loc_11508, hlo_136⟩ :=
    exists_smooth_center_chart p Z (π.base ξ) h_loc_568
  have hZU : restrict_ideal_sheaf Z U = cc.coordinate_stratum_ideal_1 S :=
    coordinate_ideal_span_restriction hU cc Z S hlo_136
  have h_mem_729 : ξ ∈ (TopologicalSpace.Opens.map π.base).obj U := h_loc_11508
  obtain ⟨s, hs, h_arg_7208⟩ := ideal_morphism_restrict π cc S hπ hZU ξ h_mem_729
  set B := blowup_chart_data π cc S hπ hZU s hs with h_arg_4920
  have hV : IsAffineOpen B.domain := chart_domain_eq hU hπ hZU hs
  set φ := (π.appLE U B.domain B.domain_le_preimage).hom with h_loc_3056
  set P : Ideal Γ(X₁, B.domain) := (hV.primeIdealOf ⟨ξ, h_arg_7208⟩).asIdeal with h_loc_20177
  have hPprime : P.IsPrime := (hV.primeIdealOf ⟨ξ, h_arg_7208⟩).isPrime
  have h_loc_17217 : (pullback_ideal_sheaf π Z).ideal ⟨B.domain, hV⟩
      = Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s} :=
    exceptional_ideal_on_chart hU hπ hZU hs
  have h_loc_22316 : B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s ∈ P := by
    have h := (mem_support_iff_ideal_le_prime (pullback_ideal_sheaf π Z) hV ⟨ξ, h_arg_7208⟩).mp h_mem_2080
    rw [h_loc_17217] at h
    exact h (Ideal.mem_span_singleton_self _)
  have h_le_2850 : J'.ideal ⟨B.domain, hV⟩ ≤ P :=
    (mem_support_iff_ideal_le_prime J' hV ⟨ξ, h_arg_7208⟩).mp h_loc_18796
  have h_surj_15 : φ (cc.exists_geometric_bound_of_generators s) = B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s := B.chart_iso_preserves_generators
  have hφ : ∀ i ∈ S, i ≠ s → φ (cc.exists_geometric_bound_of_generators i) = B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators i * B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s := by
    intro i hi his
    exact B.blowup_coordinate_mul_pivot i hi his
  have hy : B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s ∈ nonZeroDivisors Γ(X₁, B.domain) :=
    coordinate_mem_non_zero_divisors hV B.exists_chart_for_parameter_fiber s
  set e0 := blowup_chart_coordinate hU hπ hZU hs with he0
  set e : (Γ(X₁, B.domain) ⧸ Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) ≃+*
      MvPolynomial ↥(S.erase s)
        (Γ(X, U) ⧸ Ideal.span (cc.exists_geometric_bound_of_generators '' (S : Set (Fin m)))) :=
    e0.trans (MvPolynomial.mapEquiv (↥(S.erase s)) (Ideal.quotEquivOfEq hlo_136)) with h_arg_11472
  have heC : ∀ a : Γ(X, U), e (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.exists_geometric_bound_of_generators '' (S : Set (Fin m)))) a) := by
    intro a
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) (φ a))
        = MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
      chart_quotient_mk_constant hU hπ hZU hs a
    show MvPolynomial.map (Ideal.quotEquivOfEq hlo_136).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) (φ a)))
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.exists_geometric_bound_of_generators '' (S : Set (Fin m)))) a)
    rw [h1, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (Ideal.quotEquivOfEq_mk hlo_136 a)
  have heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators t.1))
        = MvPolynomial.X t := by
    intro t
    obtain ⟨polynomial_criterion_of_level_bounds, htS⟩ := Finset.mem_erase.mp t.2
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators t.1))
        = MvPolynomial.X ⟨t.1, Finset.mem_erase.mpr ⟨polynomial_criterion_of_level_bounds, htS⟩⟩ :=
      chart_quotient_mk_variable hU hπ hZU hs t.1 htS polynomial_criterion_of_level_bounds
    show MvPolynomial.map (Ideal.quotEquivOfEq hlo_136).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s}) (B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators t.1)))
      = MvPolynomial.X t
    rw [h1]
    exact MvPolynomial.map_X _ _
  have h_loc_2095 : ∀ Q : Ideal Γ(X₁, B.domain), Q.IsPrime → Q ≤ P → B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s ∈ Q → P ≤ Q := by
    intro Q hQ hQP h_loc_22216
    have := hQ
    obtain ⟨pt, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := prime_ideal_of_surjective hV ⟨Q, hQ⟩
    have h_loc_13652 : (pt : X₁) ∈ (pullback_ideal_sheaf π Z).support := by
      rw [mem_support_iff_ideal_le_prime (pullback_ideal_sheaf π Z) hV pt, exists_ad_nilpotent_eigenvector_of_row_pairings, h_loc_17217]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h_loc_22216)
    have hcont : Continuous (hV.fromSpec.base) := hV.fromSpec.base.hom.continuous
    have h_loc_22153 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ≤ hV.primeIdealOf ⟨ξ, h_arg_7208⟩ := hQP
    have hmem : hV.primeIdealOf ⟨ξ, h_arg_7208⟩ ∈
        closure ({(⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))} :
          Set (PrimeSpectrum Γ(X₁, B.domain))) :=
      (PrimeSpectrum.le_iff_mem_closure _ _).mp h_loc_22153
    have h_mem_1235 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, h_arg_7208⟩) = ξ :=
      hV.fromSpec_primeIdealOf ⟨ξ, h_arg_7208⟩
    have h_mem_1557 : hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) = (pt : X₁) := by
      rw [← exists_ad_nilpotent_eigenvector_of_row_pairings]
      exact hV.fromSpec_primeIdealOf pt
    have hpre : IsClosed (hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁))) :=
      IsClosed.preimage hcont isClosed_closure
    have h_loc_10403 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ∈
        hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁)) := by
      show hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))
        ∈ closure ({(pt : X₁)} : Set X₁)
      rw [h_mem_1557]
      exact subset_closure rfl
    have h_mem_378 := closure_minimal (Set.singleton_subset_iff.mpr h_loc_10403) hpre hmem
    have h2 : ξ ∈ closure ({(pt : X₁)} : Set X₁) := by
      have h3 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, h_arg_7208⟩)
          ∈ closure ({(pt : X₁)} : Set X₁) := h_mem_378
      rwa [h_mem_1235] at h3
    have hxx := generic_point_mem_open h_loc_18062 h_subset_78 h_le_3171 hclosed
      hξ h_loc_13652 h2
    have h_loc_24604 : pt = (⟨ξ, h_arg_7208⟩ : ↥(B.domain)) := Subtype.ext hxx
    rw [h_loc_24604] at exists_ad_nilpotent_eigenvector_of_row_pairings
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal exists_ad_nilpotent_eigenvector_of_row_pairings)
  have h_loc_6337 : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ order_at_least_locus J c := by
    intro x hx _
    rw [mem_order_at_least_locus]
    exact le_of_eq (h_loc_11950 x hx).symm
  have h_le_6500 : J.ideal ⟨U, hU⟩ ≤ Ideal.span (cc.exists_geometric_bound_of_generators '' (S : Set (Fin m))) ^ c := by
    have h := coordinate_stratum_local_equations p hU cc Z S hZU c J h_loc_6337
    rw [hlo_136] at h
    exact h
  have is_unit_of_matrix_base_change : Ideal.map φ (J.ideal ⟨U, hU⟩)
      ≤ Ideal.span {B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators s ^ c} * J'.ideal ⟨B.domain, hV⟩ := by
    have h1 : (J.comap π).ideal ⟨B.domain, hV⟩ = Ideal.map φ (J.ideal ⟨U, hU⟩) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_affine J π ⟨U, hU⟩
        ⟨B.domain, hV⟩ B.domain_le_preimage
    have h2 : ((pullback_ideal_sheaf π Z) ^ c * J').ideal ⟨B.domain, hV⟩
        = ((pullback_ideal_sheaf π Z).ideal ⟨B.domain, hV⟩) ^ c * J'.ideal ⟨B.domain, hV⟩ := by
      rw [show ((pullback_ideal_sheaf π Z) ^ c * J').ideal ⟨B.domain, hV⟩
          = ((pullback_ideal_sheaf π Z) ^ c).ideal ⟨B.domain, hV⟩ * J'.ideal ⟨B.domain, hV⟩ from rfl,
        AlgebraicGeometry.Scheme.IdealSheafData.ideal_pow]
      rfl
    rw [← h1, ← trace_bound_of_entry_bounds, h2, h_loc_17217, ← Ideal.span_singleton_pow]
  have h_le_4222 := coordinate_transform_factorization φ cc.exists_geometric_bound_of_generators B.exists_chart_for_parameter_fiber.exists_geometric_bound_of_generators S s hs h_surj_15 hφ hy
    e heC heX P h_loc_22316 h_loc_2095 c (J.ideal ⟨U, hU⟩) h_le_6500 (J'.ideal ⟨B.domain, hV⟩) h_le_2850 is_unit_of_matrix_base_change
  have h_prime_3 : (Ideal.comap φ P).IsPrime := Ideal.comap_isPrime φ P
  obtain ⟨exists_specialization_aeval_ne_zero, h_arg_5766⟩ :=
    prime_ideal_of_surjective hU ⟨Ideal.comap φ P, h_prime_3⟩
  have h_mem_182 : (exists_specialization_aeval_ne_zero : X) ∈ Z.support := by
    rw [mem_support_iff_ideal_le_prime Z hU exists_specialization_aeval_ne_zero, h_arg_5766, hlo_136]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hi
    show cc.exists_geometric_bound_of_generators i ∈ Ideal.comap φ P
    rw [Ideal.mem_comap]
    by_cases his : i = s
    · subst his
      rw [h_surj_15]
      exact h_loc_22316
    · rw [hφ i hiS his]
      exact Ideal.mul_mem_left _ _ h_loc_22316
  have horder : ((c + 1 : ℕ) : ℕ∞) ≤ ideal_order_at J (exists_specialization_aeval_ne_zero : X) := by
    refine le_order_of_ideal_le_prime_pow J hU exists_specialization_aeval_ne_zero (c + 1) ?_
    rw [h_arg_5766]
    exact h_le_4222
  rw [h_loc_11950 _ h_mem_182] at horder
  have hcc : c + 1 ≤ c := by exact_mod_cast horder
  omega

end SchemeGeometry_7

end
